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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "<SymM default value>"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0_spec__0(lean_object* v_msgData_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_){
_start:
{
lean_object* v___x_242_; lean_object* v_env_243_; uint8_t v___x_244_; lean_object* v_env_245_; lean_object* v___x_246_; lean_object* v_toCold_247_; lean_object* v_mctx_248_; lean_object* v_lctx_249_; lean_object* v_options_250_; lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v_tag_253_; 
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
v___x_252_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_252_, 0, v___x_251_);
lean_ctor_set(v___x_252_, 1, v_msgData_236_);
v_tag_253_ = 0;
struct lean_results_1 _res = {v___x_252_, v_tag_253_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0_spec__0___boxed(lean_object* v_msgData_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_){
_start:
{
lean_object* v_res_260_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0_spec__0(v_msgData_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_);
v_res_260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_260_, 0, _res.v0);
}
lean_dec(v___y_258_);
lean_dec_ref(v___y_257_);
lean_dec(v___y_256_);
lean_dec_ref(v___y_255_);
return v_res_260_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___redArg(lean_object* v_msg_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v_ref_267_; lean_object* v___y_268_; uint8_t v___y_269_; lean_object* v___x_270_; uint8_t v_tag_271_; 
v_ref_267_ = lean_ctor_get(v___y_264_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0_spec__0(v_msg_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
lean_inc(v_ref_267_);
v___x_270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_270_, 0, v_ref_267_);
lean_ctor_set(v___x_270_, 1, v___y_268_);
v_tag_271_ = 1;
struct lean_results_1 _res = {v___x_270_, v_tag_271_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___redArg___boxed(lean_object* v_msg_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
lean_object* v_res_278_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___redArg(v_msg_272_, v___y_273_, v___y_274_, v___y_275_, v___y_276_);
v_res_278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_278_, 0, _res.v0);
}
lean_dec(v___y_276_);
lean_dec_ref(v___y_275_);
lean_dec(v___y_274_);
lean_dec_ref(v___y_273_);
return v_res_278_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__1(void){
_start:
{
lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_280_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__0));
v___x_281_ = l_Lean_stringToMessageData(v___x_280_);
return v___x_281_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2(lean_object* v_x_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_){
_start:
{
lean_object* v___x_291_; 
v___x_291_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__1, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___redArg(v___x_291_, v___y_286_, v___y_287_, v___y_288_, v___y_289_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2___boxed(lean_object* v_x_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___lam__2(v_x_294_, v___y_295_, v___y_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
lean_dec(v___y_297_);
lean_dec_ref(v___y_296_);
lean_dec_ref(v___y_295_);
lean_dec_ref(v_x_294_);
return v_res_303_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__3(void){
_start:
{
lean_object* v___f_307_; lean_object* v___f_308_; lean_object* v___f_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; 
v___f_307_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__2));
v___f_308_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__1));
v___f_309_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__0));
v___x_310_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__3));
v___x_311_ = lean_unsigned_to_nat(0u);
v___x_312_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_313_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_313_, 0, v___x_312_);
lean_ctor_set(v___x_313_, 1, v___x_311_);
lean_ctor_set(v___x_313_, 2, v___x_312_);
lean_ctor_set(v___x_313_, 3, v___x_310_);
lean_ctor_set(v___x_313_, 4, v___f_309_);
lean_ctor_set(v___x_313_, 5, v___f_308_);
lean_ctor_set(v___x_313_, 6, v___f_307_);
return v___x_313_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default(void){
_start:
{
lean_object* v___x_314_; 
v___x_314_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__3, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default___closed__3);
return v___x_314_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0(lean_object* v_00_u03b1_315_, lean_object* v_msg_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___redArg(v_msg_316_, v___y_319_, v___y_320_, v___y_321_, v___y_322_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0___boxed(lean_object* v_00_u03b1_326_, lean_object* v_msg_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
lean_object* v_res_335_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default_spec__0(v_00_u03b1_326_, v_msg_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_);
v_res_335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_335_, 0, _res.v0);
}
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
lean_dec(v___y_329_);
lean_dec_ref(v___y_328_);
return v_res_335_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr(void){
_start:
{
lean_object* v___x_336_; 
v___x_336_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default;
return v___x_336_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0___closed__0(void){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_337_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_338_ = lean_unsigned_to_nat(0u);
v___x_339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_339_, 0, v___x_338_);
lean_ctor_set(v___x_339_, 1, v___x_337_);
return v___x_339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0(lean_object* v_x_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
lean_object* v___x_343_; 
v___x_343_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0___closed__0, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0___closed__0);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0___boxed(lean_object* v_x_344_, lean_object* v___y_345_, lean_object* v___y_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__0(v_x_344_, v___y_345_, v___y_346_);
lean_dec_ref(v___y_346_);
lean_dec_ref(v___y_345_);
lean_dec(v_x_344_);
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__1(lean_object* v_x_348_, lean_object* v___y_349_){
_start:
{
lean_object* v___x_350_; 
v___x_350_ = lean_box(0);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__1___boxed(lean_object* v_x_351_, lean_object* v___y_352_){
_start:
{
lean_object* v_res_353_; 
v_res_353_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___lam__1(v_x_351_, v___y_352_);
lean_dec_ref(v___y_352_);
lean_dec_ref(v_x_351_);
return v_res_353_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__2(void){
_start:
{
lean_object* v___f_356_; lean_object* v___f_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; 
v___f_356_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__1));
v___f_357_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__0));
v___x_358_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_359_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegmentDescr_default;
v___x_360_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_360_, 0, v___x_359_);
lean_ctor_set(v___x_360_, 1, v___x_358_);
lean_ctor_set(v___x_360_, 2, v___f_357_);
lean_ctor_set(v___x_360_, 3, v___f_356_);
return v___x_360_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default(void){
_start:
{
lean_object* v___x_361_; 
v___x_361_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default___closed__2);
return v___x_361_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment(void){
_start:
{
lean_object* v___x_362_; 
v___x_362_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSegment_default;
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_Segment_liftMem(lean_object* v_segment_363_, lean_object* v_x_364_, lean_object* v_mem_365_){
_start:
{
lean_object* v_liftMemProof_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; 
v_liftMemProof_366_ = lean_ctor_get(v_segment_363_, 1);
lean_inc_ref(v_liftMemProof_366_);
lean_dec_ref(v_segment_363_);
v___x_367_ = lean_unsigned_to_nat(2u);
v___x_368_ = lean_mk_empty_array_with_capacity(v___x_367_);
v___x_369_ = lean_array_push(v___x_368_, v_x_364_);
v___x_370_ = lean_array_push(v___x_369_, v_mem_365_);
v___x_371_ = l_Lean_Expr_beta(v_liftMemProof_366_, v___x_370_);
return v___x_371_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__1(void){
_start:
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_374_ = lean_box(0);
v___x_375_ = lean_unsigned_to_nat(16u);
v___x_376_ = lean_mk_array(v___x_375_, v___x_374_);
return v___x_376_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2(void){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_377_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__1);
v___x_378_ = lean_unsigned_to_nat(0u);
v___x_379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_379_, 0, v___x_378_);
lean_ctor_set(v___x_379_, 1, v___x_377_);
return v___x_379_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__3(void){
_start:
{
lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_380_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2);
v___x_381_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__0));
v___x_382_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvUniverse_default;
v___x_383_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_383_, 0, v___x_382_);
lean_ctor_set(v___x_383_, 1, v___x_381_);
lean_ctor_set(v___x_383_, 2, v___x_380_);
return v___x_383_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default(void){
_start:
{
lean_object* v___x_384_; 
v___x_384_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__3, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__3_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__3);
return v___x_384_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo(void){
_start:
{
lean_object* v___x_385_; 
v___x_385_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default;
return v___x_385_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__2(void){
_start:
{
lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; 
v___x_389_ = lean_box(0);
v___x_390_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__1));
v___x_391_ = l_Lean_mkConst(v___x_390_, v___x_389_);
return v___x_391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType(lean_object* v_info_392_){
_start:
{
lean_object* v_width_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; 
v_width_393_ = lean_ctor_get(v_info_392_, 3);
lean_inc(v_width_393_);
lean_dec_ref(v_info_392_);
v___x_394_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_bvType___closed__2);
v___x_395_ = l_Lean_mkNatLit(v_width_393_);
v___x_396_ = l_Lean_Expr_app___override(v___x_394_, v___x_395_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_appToBv(lean_object* v_info_397_, lean_object* v_e_398_){
_start:
{
lean_object* v_toBv_399_; lean_object* v___x_400_; 
v_toBv_399_ = lean_ctor_get(v_info_397_, 4);
lean_inc_ref(v_toBv_399_);
lean_dec_ref(v_info_397_);
v___x_400_ = l_Lean_Expr_app___override(v_toBv_399_, v_e_398_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_appToSort(lean_object* v_info_401_, lean_object* v_bv_402_){
_start:
{
lean_object* v_toSort_403_; lean_object* v___x_404_; 
v_toSort_403_ = lean_ctor_get(v_info_401_, 5);
lean_inc_ref(v_toSort_403_);
lean_dec_ref(v_info_401_);
v___x_404_ = l_Lean_Expr_app___override(v_toSort_403_, v_bv_402_);
return v___x_404_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__2(void){
_start:
{
lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_409_ = lean_box(0);
v___x_410_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__1));
v___x_411_ = l_Lean_Expr_const___override(v___x_410_, v___x_409_);
return v___x_411_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__5(void){
_start:
{
lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_416_ = lean_box(0);
v___x_417_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__4));
v___x_418_ = l_Lean_mkConst(v___x_417_, v___x_416_);
return v___x_418_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__8(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_422_ = lean_unsigned_to_nat(1u);
v___x_423_ = l_Lean_Level_ofNat(v___x_422_);
return v___x_423_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__9(void){
_start:
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_424_ = lean_box(0);
v___x_425_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__8, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__8_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__8);
v___x_426_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_426_, 0, v___x_425_);
lean_ctor_set(v___x_426_, 1, v___x_424_);
return v___x_426_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__10(void){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
v___x_427_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__9, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__9_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__9);
v___x_428_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__7));
v___x_429_ = l_Lean_mkConst(v___x_428_, v___x_427_);
return v___x_429_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__13(void){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_433_ = lean_box(0);
v___x_434_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__12));
v___x_435_ = l_Lean_mkConst(v___x_434_, v___x_433_);
return v___x_435_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__16(void){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; 
v___x_440_ = lean_box(0);
v___x_441_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__15));
v___x_442_ = l_Lean_mkConst(v___x_441_, v___x_440_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard(lean_object* v_info_443_, lean_object* v_bv_444_){
_start:
{
lean_object* v_width_445_; lean_object* v_size_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v_size_451_; lean_object* v___x_452_; lean_object* v_ult_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; 
v_width_445_ = lean_ctor_get(v_info_443_, 3);
lean_inc(v_width_445_);
v_size_446_ = lean_ctor_get(v_info_443_, 6);
lean_inc(v_size_446_);
lean_dec_ref(v_info_443_);
v___x_447_ = l_BitVec_ofNat(v_width_445_, v_size_446_);
lean_dec(v_size_446_);
v___x_448_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__2);
v___x_449_ = l_Lean_mkNatLit(v_width_445_);
v___x_450_ = l_Lean_mkNatLit(v___x_447_);
lean_inc_ref(v___x_449_);
v_size_451_ = l_Lean_mkAppB(v___x_448_, v___x_449_, v___x_450_);
v___x_452_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__5, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__5_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__5);
v_ult_453_ = l_Lean_mkApp3(v___x_452_, v___x_449_, v_bv_444_, v_size_451_);
v___x_454_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__10, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__10_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__10);
v___x_455_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__13, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__13_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__13);
v___x_456_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__16, &l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__16_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuard___closed__16);
v___x_457_ = l_Lean_mkApp3(v___x_454_, v___x_455_, v_ult_453_, v___x_456_);
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkInImage(lean_object* v_info_458_, lean_object* v_bv_459_){
_start:
{
lean_object* v_inImage_460_; lean_object* v___x_461_; 
v_inImage_460_ = lean_ctor_get(v_info_458_, 9);
lean_inc_ref(v_inImage_460_);
lean_dec_ref(v_info_458_);
v___x_461_ = l_Lean_Expr_app___override(v_inImage_460_, v_bv_459_);
return v___x_461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem(lean_object* v_level_474_, lean_object* v_type_475_, lean_object* v_list_476_, lean_object* v_e_477_){
_start:
{
lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v_listType_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_478_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__1));
v___x_479_ = lean_box(0);
lean_inc(v_level_474_);
v___x_480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_480_, 0, v_level_474_);
lean_ctor_set(v___x_480_, 1, v___x_479_);
lean_inc_ref_n(v___x_480_, 2);
v___x_481_ = l_Lean_mkConst(v___x_478_, v___x_480_);
lean_inc_ref_n(v_type_475_, 2);
v_listType_482_ = l_Lean_Expr_app___override(v___x_481_, v_type_475_);
v___x_483_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__4));
v___x_484_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_484_, 0, v_level_474_);
lean_ctor_set(v___x_484_, 1, v___x_480_);
v___x_485_ = l_Lean_mkConst(v___x_483_, v___x_484_);
v___x_486_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_mkListMem___closed__6));
v___x_487_ = l_Lean_mkConst(v___x_486_, v___x_480_);
v___x_488_ = l_Lean_Expr_app___override(v___x_487_, v_type_475_);
v___x_489_ = l_Lean_mkApp5(v___x_485_, v_type_475_, v_listType_482_, v___x_488_, v_list_476_, v_e_477_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof(lean_object* v_info_502_, lean_object* v_bv_503_, lean_object* v_imageProof_504_){
_start:
{
lean_object* v_type_505_; lean_object* v_level_506_; lean_object* v_width_507_; lean_object* v_size_508_; lean_object* v_elemList_509_; lean_object* v_elemListLt_510_; lean_object* v_elemListLength_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; 
v_type_505_ = lean_ctor_get(v_info_502_, 0);
lean_inc_ref(v_type_505_);
v_level_506_ = lean_ctor_get(v_info_502_, 1);
lean_inc(v_level_506_);
v_width_507_ = lean_ctor_get(v_info_502_, 3);
lean_inc(v_width_507_);
v_size_508_ = lean_ctor_get(v_info_502_, 6);
lean_inc(v_size_508_);
v_elemList_509_ = lean_ctor_get(v_info_502_, 7);
lean_inc_ref(v_elemList_509_);
v_elemListLt_510_ = lean_ctor_get(v_info_502_, 8);
lean_inc_ref(v_elemListLt_510_);
v_elemListLength_511_ = lean_ctor_get(v_info_502_, 10);
lean_inc_ref(v_elemListLength_511_);
lean_dec_ref(v_info_502_);
v___x_512_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkGuardProof___closed__5));
v___x_513_ = lean_box(0);
v___x_514_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_514_, 0, v_level_506_);
lean_ctor_set(v___x_514_, 1, v___x_513_);
v___x_515_ = l_Lean_mkConst(v___x_512_, v___x_514_);
v___x_516_ = l_Lean_mkNatLit(v_width_507_);
v___x_517_ = l_Lean_mkNatLit(v_size_508_);
v___x_518_ = l_Lean_mkApp8(v___x_515_, v_type_505_, v___x_516_, v_elemList_509_, v_elemListLt_510_, v___x_517_, v_elemListLength_511_, v_bv_503_, v_imageProof_504_);
return v___x_518_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___redArg(lean_object* v_a_519_, lean_object* v_x_520_){
_start:
{
if (!lean_is_scalar(v_x_520_))
{
lean_object* v_key_522_; lean_object* v_value_523_; lean_object* v_tail_524_; uint8_t v___x_525_; 
v_key_522_ = lean_ctor_get(v_x_520_, 0);
v_value_523_ = lean_ctor_get(v_x_520_, 1);
v_tail_524_ = lean_ctor_get(v_x_520_, 2);
v___x_525_ = lean_expr_eqv(v_key_522_, v_a_519_);
if (v___x_525_ == 0)
{
v_x_520_ = v_tail_524_;
goto _start;
}
else
{
lean_object* v___x_527_; 
lean_inc(v_value_523_);
v___x_527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_527_, 0, v_value_523_);
return v___x_527_;
}
}
else
{
lean_object* v___x_521_; 
v___x_521_ = lean_box(0);
return v___x_521_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_a_528_, lean_object* v_x_529_){
_start:
{
lean_object* v_res_530_; 
v_res_530_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___redArg(v_a_528_, v_x_529_);
lean_dec(v_x_529_);
lean_dec_ref(v_a_528_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___redArg(lean_object* v_m_531_, lean_object* v_a_532_){
_start:
{
lean_object* v_buckets_533_; lean_object* v___x_534_; uint64_t v___x_535_; uint64_t v___x_536_; uint64_t v___x_537_; uint64_t v_fold_538_; uint64_t v___x_539_; uint64_t v___x_540_; uint64_t v___x_541_; size_t v___x_542_; size_t v___x_543_; size_t v___x_544_; size_t v___x_545_; size_t v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; 
v_buckets_533_ = lean_ctor_get(v_m_531_, 1);
v___x_534_ = lean_array_get_size(v_buckets_533_);
v___x_535_ = l_Lean_Expr_hash(v_a_532_);
v___x_536_ = 32ULL;
v___x_537_ = lean_uint64_shift_right(v___x_535_, v___x_536_);
v_fold_538_ = lean_uint64_xor(v___x_535_, v___x_537_);
v___x_539_ = 16ULL;
v___x_540_ = lean_uint64_shift_right(v_fold_538_, v___x_539_);
v___x_541_ = lean_uint64_xor(v_fold_538_, v___x_540_);
v___x_542_ = lean_uint64_to_usize(v___x_541_);
v___x_543_ = lean_usize_of_nat(v___x_534_);
v___x_544_ = ((size_t)1ULL);
v___x_545_ = lean_usize_sub(v___x_543_, v___x_544_);
v___x_546_ = lean_usize_land(v___x_542_, v___x_545_);
v___x_547_ = lean_array_uget_borrowed(v_buckets_533_, v___x_546_);
v___x_548_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___redArg(v_a_532_, v___x_547_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___redArg___boxed(lean_object* v_m_549_, lean_object* v_a_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___redArg(v_m_549_, v_a_550_);
lean_dec_ref(v_a_550_);
lean_dec_ref(v_m_549_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f(lean_object* v_info_552_, lean_object* v_e_553_){
_start:
{
lean_object* v_segments_554_; lean_object* v_segmentIdx_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v_segments_554_ = lean_ctor_get(v_info_552_, 1);
v_segmentIdx_555_ = lean_ctor_get(v_info_552_, 2);
v___x_556_ = l_Lean_Expr_getAppFn(v_e_553_);
v___x_557_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___redArg(v_segmentIdx_555_, v___x_556_);
lean_dec_ref(v___x_556_);
if (!lean_is_scalar(v___x_557_))
{
lean_object* v_val_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_570_; 
v_val_559_ = lean_ctor_get(v___x_557_, 0);
v_isSharedCheck_570_ = !lean_is_exclusive(v___x_557_);
if (v_isSharedCheck_570_ == 0)
{
v___x_561_ = v___x_557_;
v_isShared_562_ = v_isSharedCheck_570_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_val_559_);
lean_dec(v___x_557_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_570_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v___x_563_; uint8_t v___x_564_; 
v___x_563_ = lean_array_get_size(v_segments_554_);
v___x_564_ = lean_nat_dec_lt(v_val_559_, v___x_563_);
if (v___x_564_ == 0)
{
lean_object* v___x_565_; 
lean_del_object(v___x_561_);
lean_dec(v_val_559_);
v___x_565_ = lean_box(0);
return v___x_565_;
}
else
{
lean_object* v___x_566_; lean_object* v___x_568_; 
v___x_566_ = lean_array_fget_borrowed(v_segments_554_, v_val_559_);
lean_dec(v_val_559_);
lean_inc(v___x_566_);
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 0, v___x_566_);
v___x_568_ = v___x_561_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v___x_566_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
return v___x_568_;
}
}
}
}
else
{
lean_object* v___x_558_; 
v___x_558_ = lean_box(0);
return v___x_558_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f___boxed(lean_object* v_info_571_, lean_object* v_e_572_){
_start:
{
lean_object* v_res_573_; 
v_res_573_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f(v_info_571_, v_e_572_);
lean_dec_ref(v_e_572_);
lean_dec_ref(v_info_571_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0(lean_object* v_00_u03b2_574_, lean_object* v_m_575_, lean_object* v_a_576_){
_start:
{
lean_object* v___x_577_; 
v___x_577_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___redArg(v_m_575_, v_a_576_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___boxed(lean_object* v_00_u03b2_578_, lean_object* v_m_579_, lean_object* v_a_580_){
_start:
{
lean_object* v_res_581_; 
v_res_581_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0(v_00_u03b2_578_, v_m_579_, v_a_580_);
lean_dec_ref(v_a_580_);
lean_dec_ref(v_m_579_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0(lean_object* v_00_u03b2_582_, lean_object* v_a_583_, lean_object* v_x_584_){
_start:
{
lean_object* v___x_585_; 
v___x_585_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___redArg(v_a_583_, v_x_584_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_586_, lean_object* v_a_587_, lean_object* v_x_588_){
_start:
{
lean_object* v_res_589_; 
v_res_589_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0_spec__0(v_00_u03b2_586_, v_a_587_, v_x_588_);
lean_dec(v_x_588_);
lean_dec_ref(v_a_587_);
return v_res_589_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof_spec__0(lean_object* v_msg_590_){
_start:
{
lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_591_ = l_Lean_instInhabitedExpr;
v___x_592_ = lean_panic_fn_borrowed(v___x_591_, v_msg_590_);
return v___x_592_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof(lean_object* v_info_596_, lean_object* v_e_597_){
_start:
{
lean_object* v___x_598_; 
v___x_598_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f(v_info_596_, v_e_597_);
if (!lean_is_scalar(v___x_598_))
{
lean_object* v_val_612_; lean_object* v_toSegmentDescr_613_; lean_object* v_mkMem_614_; lean_object* v___x_615_; lean_object* v___x_616_; 
v_val_612_ = lean_ctor_get(v___x_598_, 0);
lean_inc(v_val_612_);
lean_dec_ref_known(v___x_598_, 1);
v_toSegmentDescr_613_ = lean_ctor_get(v_val_612_, 0);
v_mkMem_614_ = lean_ctor_get(v_toSegmentDescr_613_, 4);
lean_inc_ref(v_mkMem_614_);
lean_inc_ref(v_e_597_);
v___x_615_ = lean_apply_1(v_mkMem_614_, v_e_597_);
v___x_616_ = l_Lean_Meta_Tactic_BVDecide_EPR_Segment_liftMem(v_val_612_, v_e_597_, v___x_615_);
return v___x_616_;
}
else
{
lean_object* v_toBvUniverse_599_; lean_object* v_type_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
v_toBvUniverse_599_ = lean_ctor_get(v_info_596_, 0);
v_type_600_ = lean_ctor_get(v_toBvUniverse_599_, 0);
v___x_601_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__0));
v___x_602_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__1));
v___x_603_ = lean_unsigned_to_nat(363u);
v___x_604_ = lean_unsigned_to_nat(12u);
v___x_605_ = lean_expr_dbg_to_string(v_e_597_);
lean_dec_ref(v_e_597_);
v___x_606_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__2));
v___x_607_ = lean_string_append(v___x_605_, v___x_606_);
v___x_608_ = lean_expr_dbg_to_string(v_type_600_);
v___x_609_ = lean_string_append(v___x_607_, v___x_608_);
lean_dec_ref(v___x_608_);
v___x_610_ = l_mkPanicMessageWithDecl(v___x_601_, v___x_602_, v___x_603_, v___x_604_, v___x_609_);
lean_dec_ref(v___x_609_);
v___x_611_ = l_panic___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof_spec__0(v___x_610_);
return v___x_611_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___boxed(lean_object* v_info_617_, lean_object* v_e_618_){
_start:
{
lean_object* v_res_619_; 
v_res_619_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof(v_info_617_, v_e_618_);
lean_dec_ref(v_info_617_);
return v_res_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkIdxProof_x3f(lean_object* v_info_620_, lean_object* v_e_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f(v_info_620_, v_e_621_);
if (!lean_is_scalar(v___x_622_))
{
lean_object* v_val_624_; lean_object* v_toSegmentDescr_625_; lean_object* v_liftIdxProof_626_; lean_object* v_mkIdx_x3f_627_; lean_object* v___x_628_; 
v_val_624_ = lean_ctor_get(v___x_622_, 0);
lean_inc(v_val_624_);
lean_dec_ref_known(v___x_622_, 1);
v_toSegmentDescr_625_ = lean_ctor_get(v_val_624_, 0);
lean_inc_ref(v_toSegmentDescr_625_);
v_liftIdxProof_626_ = lean_ctor_get(v_val_624_, 2);
lean_inc_ref(v_liftIdxProof_626_);
lean_dec(v_val_624_);
v_mkIdx_x3f_627_ = lean_ctor_get(v_toSegmentDescr_625_, 5);
lean_inc_ref(v_mkIdx_x3f_627_);
lean_dec_ref(v_toSegmentDescr_625_);
lean_inc_ref(v_e_621_);
v___x_628_ = lean_apply_1(v_mkIdx_x3f_627_, v_e_621_);
if (!lean_is_scalar(v___x_628_))
{
lean_object* v_val_629_; lean_object* v___x_631_; uint8_t v_isShared_632_; uint8_t v_isSharedCheck_639_; 
v_val_629_ = lean_ctor_get(v___x_628_, 0);
v_isSharedCheck_639_ = !lean_is_exclusive(v___x_628_);
if (v_isSharedCheck_639_ == 0)
{
v___x_631_ = v___x_628_;
v_isShared_632_ = v_isSharedCheck_639_;
goto v_resetjp_630_;
}
else
{
lean_inc(v_val_629_);
lean_dec(v___x_628_);
v___x_631_ = lean_box(0);
v_isShared_632_ = v_isSharedCheck_639_;
goto v_resetjp_630_;
}
v_resetjp_630_:
{
lean_object* v_fst_633_; lean_object* v_snd_634_; lean_object* v___x_635_; lean_object* v___x_637_; 
v_fst_633_ = lean_ctor_get(v_val_629_, 0);
lean_inc(v_fst_633_);
v_snd_634_ = lean_ctor_get(v_val_629_, 1);
lean_inc(v_snd_634_);
lean_dec(v_val_629_);
v___x_635_ = lean_apply_3(v_liftIdxProof_626_, v_fst_633_, v_e_621_, v_snd_634_);
if (v_isShared_632_ == 0)
{
lean_ctor_set(v___x_631_, 0, v___x_635_);
v___x_637_ = v___x_631_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(1, 1, 0);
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
else
{
lean_dec_ref(v_liftIdxProof_626_);
lean_dec_ref(v_e_621_);
return v___x_628_;
}
}
else
{
lean_object* v___x_623_; 
lean_dec_ref(v_e_621_);
v___x_623_ = lean_box(0);
return v___x_623_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkIdxProof_x3f___boxed(lean_object* v_info_640_, lean_object* v_e_641_){
_start:
{
lean_object* v_res_642_; 
v_res_642_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkIdxProof_x3f(v_info_640_, v_e_641_);
lean_dec_ref(v_info_640_);
return v_res_642_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_encode_x3f(lean_object* v_info_643_, lean_object* v_encodeArg_644_, lean_object* v_e_645_){
_start:
{
lean_object* v___x_646_; 
v___x_646_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f(v_info_643_, v_e_645_);
if (!lean_is_scalar(v___x_646_))
{
lean_object* v_val_648_; lean_object* v_encode_649_; lean_object* v___x_650_; 
v_val_648_ = lean_ctor_get(v___x_646_, 0);
lean_inc(v_val_648_);
lean_dec_ref_known(v___x_646_, 1);
v_encode_649_ = lean_ctor_get(v_val_648_, 3);
lean_inc_ref(v_encode_649_);
lean_dec(v_val_648_);
v___x_650_ = lean_apply_2(v_encode_649_, v_encodeArg_644_, v_e_645_);
return v___x_650_;
}
else
{
lean_object* v___x_647_; 
lean_dec_ref(v_e_645_);
lean_dec_ref(v_encodeArg_644_);
v___x_647_ = lean_box(0);
return v___x_647_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_encode_x3f___boxed(lean_object* v_info_651_, lean_object* v_encodeArg_652_, lean_object* v_e_653_){
_start:
{
lean_object* v_res_654_; 
v_res_654_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_encode_x3f(v_info_651_, v_encodeArg_652_, v_e_653_);
lean_dec_ref(v_info_651_);
return v_res_654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof(lean_object* v_info_663_, lean_object* v_e_664_, lean_object* v_memProof_665_){
_start:
{
lean_object* v_type_666_; lean_object* v_level_667_; lean_object* v_width_668_; lean_object* v_elemList_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; 
v_type_666_ = lean_ctor_get(v_info_663_, 0);
lean_inc_ref(v_type_666_);
v_level_667_ = lean_ctor_get(v_info_663_, 1);
lean_inc(v_level_667_);
v_width_668_ = lean_ctor_get(v_info_663_, 3);
lean_inc(v_width_668_);
v_elemList_669_ = lean_ctor_get(v_info_663_, 7);
lean_inc_ref(v_elemList_669_);
lean_dec_ref(v_info_663_);
v___x_670_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkImageProof___closed__1));
v___x_671_ = lean_box(0);
v___x_672_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_672_, 0, v_level_667_);
lean_ctor_set(v___x_672_, 1, v___x_671_);
v___x_673_ = l_Lean_mkConst(v___x_670_, v___x_672_);
v___x_674_ = l_Lean_mkNatLit(v_width_668_);
v___x_675_ = l_Lean_mkApp5(v___x_673_, v_type_666_, v___x_674_, v_elemList_669_, v_e_664_, v_memProof_665_);
return v___x_675_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof(lean_object* v_info_684_, lean_object* v_e_685_, lean_object* v_memProof_686_){
_start:
{
lean_object* v_type_687_; lean_object* v_level_688_; lean_object* v_default_689_; lean_object* v_width_690_; lean_object* v_elemList_691_; lean_object* v_elemListLt_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v_type_687_ = lean_ctor_get(v_info_684_, 0);
lean_inc_ref(v_type_687_);
v_level_688_ = lean_ctor_get(v_info_684_, 1);
lean_inc(v_level_688_);
v_default_689_ = lean_ctor_get(v_info_684_, 2);
lean_inc_ref(v_default_689_);
v_width_690_ = lean_ctor_get(v_info_684_, 3);
lean_inc(v_width_690_);
v_elemList_691_ = lean_ctor_get(v_info_684_, 7);
lean_inc_ref(v_elemList_691_);
v_elemListLt_692_ = lean_ctor_get(v_info_684_, 8);
lean_inc_ref(v_elemListLt_692_);
lean_dec_ref(v_info_684_);
v___x_693_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvUniverse_mkDecodeProof___closed__1));
v___x_694_ = lean_box(0);
v___x_695_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_695_, 0, v_level_688_);
lean_ctor_set(v___x_695_, 1, v___x_694_);
v___x_696_ = l_Lean_mkConst(v___x_693_, v___x_695_);
v___x_697_ = l_Lean_mkNatLit(v_width_690_);
v___x_698_ = l_Lean_mkApp7(v___x_696_, v_type_687_, v___x_697_, v_elemList_691_, v_elemListLt_692_, v_default_689_, v_e_685_, v_memProof_686_);
return v___x_698_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default___closed__0(void){
_start:
{
lean_object* v___x_699_; lean_object* v___x_700_; 
v___x_699_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_700_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_700_, 0, v___x_699_);
lean_ctor_set(v___x_700_, 1, v___x_699_);
lean_ctor_set(v___x_700_, 2, v___x_699_);
return v___x_700_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default(void){
_start:
{
lean_object* v___x_701_; 
v___x_701_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default___closed__0, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default___closed__0);
return v___x_701_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement(void){
_start:
{
lean_object* v___x_702_; 
v___x_702_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default;
return v___x_702_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__1(void){
_start:
{
lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; 
v___x_705_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvSortInfo_default___closed__2);
v___x_706_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__0));
v___x_707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_707_, 0, v___x_706_);
lean_ctor_set(v___x_707_, 1, v___x_705_);
return v___x_707_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default(void){
_start:
{
lean_object* v___x_708_; 
v___x_708_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default___closed__1);
return v___x_708_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements(void){
_start:
{
lean_object* v___x_709_; 
v___x_709_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElements_default;
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_x_710_, lean_object* v_x_711_){
_start:
{
if (!lean_is_scalar(v_x_711_))
{
lean_object* v_key_712_; lean_object* v_value_713_; lean_object* v_tail_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_737_; 
v_key_712_ = lean_ctor_get(v_x_711_, 0);
v_value_713_ = lean_ctor_get(v_x_711_, 1);
v_tail_714_ = lean_ctor_get(v_x_711_, 2);
v_isSharedCheck_737_ = !lean_is_exclusive(v_x_711_);
if (v_isSharedCheck_737_ == 0)
{
v___x_716_ = v_x_711_;
v_isShared_717_ = v_isSharedCheck_737_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_tail_714_);
lean_inc(v_value_713_);
lean_inc(v_key_712_);
lean_dec(v_x_711_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_737_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v___x_718_; uint64_t v___x_719_; uint64_t v___x_720_; uint64_t v___x_721_; uint64_t v_fold_722_; uint64_t v___x_723_; uint64_t v___x_724_; uint64_t v___x_725_; size_t v___x_726_; size_t v___x_727_; size_t v___x_728_; size_t v___x_729_; size_t v___x_730_; lean_object* v___x_731_; lean_object* v___x_733_; 
v___x_718_ = lean_array_get_size(v_x_710_);
v___x_719_ = l_Lean_Expr_hash(v_key_712_);
v___x_720_ = 32ULL;
v___x_721_ = lean_uint64_shift_right(v___x_719_, v___x_720_);
v_fold_722_ = lean_uint64_xor(v___x_719_, v___x_721_);
v___x_723_ = 16ULL;
v___x_724_ = lean_uint64_shift_right(v_fold_722_, v___x_723_);
v___x_725_ = lean_uint64_xor(v_fold_722_, v___x_724_);
v___x_726_ = lean_uint64_to_usize(v___x_725_);
v___x_727_ = lean_usize_of_nat(v___x_718_);
v___x_728_ = ((size_t)1ULL);
v___x_729_ = lean_usize_sub(v___x_727_, v___x_728_);
v___x_730_ = lean_usize_land(v___x_726_, v___x_729_);
v___x_731_ = lean_array_uget_borrowed(v_x_710_, v___x_730_);
lean_inc(v___x_731_);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 2, v___x_731_);
v___x_733_ = v___x_716_;
goto v_reusejp_732_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v_key_712_);
lean_ctor_set(v_reuseFailAlloc_736_, 1, v_value_713_);
lean_ctor_set(v_reuseFailAlloc_736_, 2, v___x_731_);
v___x_733_ = v_reuseFailAlloc_736_;
goto v_reusejp_732_;
}
v_reusejp_732_:
{
lean_object* v___x_734_; 
v___x_734_ = lean_array_uset(v_x_710_, v___x_730_, v___x_733_);
v_x_710_ = v___x_734_;
v_x_711_ = v_tail_714_;
goto _start;
}
}
}
else
{
return v_x_710_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3___redArg(lean_object* v_i_738_, lean_object* v_source_739_, lean_object* v_target_740_){
_start:
{
lean_object* v___x_741_; uint8_t v___x_742_; 
v___x_741_ = lean_array_get_size(v_source_739_);
v___x_742_ = lean_nat_dec_lt(v_i_738_, v___x_741_);
if (v___x_742_ == 0)
{
lean_dec_ref(v_source_739_);
lean_dec(v_i_738_);
return v_target_740_;
}
else
{
lean_object* v_xs_743_; lean_object* v_es_744_; lean_object* v___x_745_; lean_object* v_source_746_; lean_object* v_target_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v_xs_743_ = lean_ensure_exclusive_array(v_source_739_);
v_es_744_ = lean_array_fget_borrowed(v_xs_743_, v_i_738_);
v___x_745_ = lean_box(0);
v_source_746_ = lean_array_fset_exclusive_no_dec(v_xs_743_, v_i_738_, v___x_745_);
v_target_747_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3_spec__4___redArg(v_target_740_, v_es_744_);
v___x_748_ = lean_unsigned_to_nat(1u);
v___x_749_ = lean_nat_add(v_i_738_, v___x_748_);
lean_dec(v_i_738_);
v_i_738_ = v___x_749_;
v_source_739_ = v_source_746_;
v_target_740_ = v_target_747_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2___redArg(lean_object* v_data_751_){
_start:
{
lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v_nbuckets_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v___x_752_ = lean_array_get_size(v_data_751_);
v___x_753_ = lean_unsigned_to_nat(2u);
v_nbuckets_754_ = lean_nat_mul(v___x_752_, v___x_753_);
v___x_755_ = lean_unsigned_to_nat(0u);
v___x_756_ = lean_box(0);
v___x_757_ = lean_mk_array(v_nbuckets_754_, v___x_756_);
v___x_758_ = lean_array_propagate_mark(v_data_751_, v___x_757_);
v___x_759_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3___redArg(v___x_755_, v_data_751_, v___x_758_);
return v___x_759_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___redArg(lean_object* v_a_760_, lean_object* v_x_761_){
_start:
{
if (!lean_is_scalar(v_x_761_))
{
lean_object* v_key_763_; lean_object* v_tail_764_; uint8_t v___x_765_; 
v_key_763_ = lean_ctor_get(v_x_761_, 0);
v_tail_764_ = lean_ctor_get(v_x_761_, 2);
v___x_765_ = lean_expr_eqv(v_key_763_, v_a_760_);
if (v___x_765_ == 0)
{
v_x_761_ = v_tail_764_;
goto _start;
}
else
{
return v___x_765_;
}
}
else
{
uint8_t v___x_762_; 
v___x_762_ = 0;
return v___x_762_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___redArg___boxed(lean_object* v_a_767_, lean_object* v_x_768_){
_start:
{
uint8_t v_res_769_; lean_object* v_r_770_; 
v_res_769_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___redArg(v_a_767_, v_x_768_);
lean_dec(v_x_768_);
lean_dec_ref(v_a_767_);
v_r_770_ = lean_box(v_res_769_);
return v_r_770_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__3___redArg(lean_object* v_a_771_, lean_object* v_b_772_, lean_object* v_x_773_){
_start:
{
if (!lean_is_scalar(v_x_773_))
{
lean_object* v_key_774_; lean_object* v_value_775_; lean_object* v_tail_776_; lean_object* v___x_778_; uint8_t v_isShared_779_; uint8_t v_isSharedCheck_788_; 
v_key_774_ = lean_ctor_get(v_x_773_, 0);
v_value_775_ = lean_ctor_get(v_x_773_, 1);
v_tail_776_ = lean_ctor_get(v_x_773_, 2);
v_isSharedCheck_788_ = !lean_is_exclusive(v_x_773_);
if (v_isSharedCheck_788_ == 0)
{
v___x_778_ = v_x_773_;
v_isShared_779_ = v_isSharedCheck_788_;
goto v_resetjp_777_;
}
else
{
lean_inc(v_tail_776_);
lean_inc(v_value_775_);
lean_inc(v_key_774_);
lean_dec(v_x_773_);
v___x_778_ = lean_box(0);
v_isShared_779_ = v_isSharedCheck_788_;
goto v_resetjp_777_;
}
v_resetjp_777_:
{
uint8_t v___x_780_; 
v___x_780_ = lean_expr_eqv(v_key_774_, v_a_771_);
if (v___x_780_ == 0)
{
lean_object* v___x_781_; lean_object* v___x_783_; 
v___x_781_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__3___redArg(v_a_771_, v_b_772_, v_tail_776_);
if (v_isShared_779_ == 0)
{
lean_ctor_set(v___x_778_, 2, v___x_781_);
v___x_783_ = v___x_778_;
goto v_reusejp_782_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v_key_774_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v_value_775_);
lean_ctor_set(v_reuseFailAlloc_784_, 2, v___x_781_);
v___x_783_ = v_reuseFailAlloc_784_;
goto v_reusejp_782_;
}
v_reusejp_782_:
{
return v___x_783_;
}
}
else
{
lean_object* v___x_786_; 
lean_dec(v_value_775_);
lean_dec(v_key_774_);
if (v_isShared_779_ == 0)
{
lean_ctor_set(v___x_778_, 1, v_b_772_);
lean_ctor_set(v___x_778_, 0, v_a_771_);
v___x_786_ = v___x_778_;
goto v_reusejp_785_;
}
else
{
lean_object* v_reuseFailAlloc_787_; 
v_reuseFailAlloc_787_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_787_, 0, v_a_771_);
lean_ctor_set(v_reuseFailAlloc_787_, 1, v_b_772_);
lean_ctor_set(v_reuseFailAlloc_787_, 2, v_tail_776_);
v___x_786_ = v_reuseFailAlloc_787_;
goto v_reusejp_785_;
}
v_reusejp_785_:
{
return v___x_786_;
}
}
}
}
else
{
lean_dec(v_b_772_);
lean_dec_ref(v_a_771_);
return v_x_773_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1___redArg(lean_object* v_m_789_, lean_object* v_a_790_, lean_object* v_b_791_){
_start:
{
lean_object* v_size_792_; lean_object* v_buckets_793_; lean_object* v___x_795_; uint8_t v_isShared_796_; uint8_t v_isSharedCheck_836_; 
v_size_792_ = lean_ctor_get(v_m_789_, 0);
v_buckets_793_ = lean_ctor_get(v_m_789_, 1);
v_isSharedCheck_836_ = !lean_is_exclusive(v_m_789_);
if (v_isSharedCheck_836_ == 0)
{
v___x_795_ = v_m_789_;
v_isShared_796_ = v_isSharedCheck_836_;
goto v_resetjp_794_;
}
else
{
lean_inc(v_buckets_793_);
lean_inc(v_size_792_);
lean_dec(v_m_789_);
v___x_795_ = lean_box(0);
v_isShared_796_ = v_isSharedCheck_836_;
goto v_resetjp_794_;
}
v_resetjp_794_:
{
lean_object* v___x_797_; uint64_t v___x_798_; uint64_t v___x_799_; uint64_t v___x_800_; uint64_t v_fold_801_; uint64_t v___x_802_; uint64_t v___x_803_; uint64_t v___x_804_; size_t v___x_805_; size_t v___x_806_; size_t v___x_807_; size_t v___x_808_; size_t v___x_809_; lean_object* v_bkt_810_; uint8_t v___x_811_; 
v___x_797_ = lean_array_get_size(v_buckets_793_);
v___x_798_ = l_Lean_Expr_hash(v_a_790_);
v___x_799_ = 32ULL;
v___x_800_ = lean_uint64_shift_right(v___x_798_, v___x_799_);
v_fold_801_ = lean_uint64_xor(v___x_798_, v___x_800_);
v___x_802_ = 16ULL;
v___x_803_ = lean_uint64_shift_right(v_fold_801_, v___x_802_);
v___x_804_ = lean_uint64_xor(v_fold_801_, v___x_803_);
v___x_805_ = lean_uint64_to_usize(v___x_804_);
v___x_806_ = lean_usize_of_nat(v___x_797_);
v___x_807_ = ((size_t)1ULL);
v___x_808_ = lean_usize_sub(v___x_806_, v___x_807_);
v___x_809_ = lean_usize_land(v___x_805_, v___x_808_);
v_bkt_810_ = lean_array_uget_borrowed(v_buckets_793_, v___x_809_);
v___x_811_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___redArg(v_a_790_, v_bkt_810_);
if (v___x_811_ == 0)
{
lean_object* v___x_812_; lean_object* v_size_x27_813_; lean_object* v___x_814_; lean_object* v_buckets_x27_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; uint8_t v___x_821_; 
v___x_812_ = lean_unsigned_to_nat(1u);
v_size_x27_813_ = lean_nat_add(v_size_792_, v___x_812_);
lean_dec(v_size_792_);
lean_inc(v_bkt_810_);
v___x_814_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_814_, 0, v_a_790_);
lean_ctor_set(v___x_814_, 1, v_b_791_);
lean_ctor_set(v___x_814_, 2, v_bkt_810_);
v_buckets_x27_815_ = lean_array_uset(v_buckets_793_, v___x_809_, v___x_814_);
v___x_816_ = lean_unsigned_to_nat(4u);
v___x_817_ = lean_nat_mul(v_size_x27_813_, v___x_816_);
v___x_818_ = lean_unsigned_to_nat(3u);
v___x_819_ = lean_nat_div(v___x_817_, v___x_818_);
lean_dec(v___x_817_);
v___x_820_ = lean_array_get_size(v_buckets_x27_815_);
v___x_821_ = lean_nat_dec_le(v___x_819_, v___x_820_);
lean_dec(v___x_819_);
if (v___x_821_ == 0)
{
lean_object* v_val_822_; lean_object* v___x_824_; 
v_val_822_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2___redArg(v_buckets_x27_815_);
if (v_isShared_796_ == 0)
{
lean_ctor_set(v___x_795_, 1, v_val_822_);
lean_ctor_set(v___x_795_, 0, v_size_x27_813_);
v___x_824_ = v___x_795_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v_size_x27_813_);
lean_ctor_set(v_reuseFailAlloc_825_, 1, v_val_822_);
v___x_824_ = v_reuseFailAlloc_825_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
return v___x_824_;
}
}
else
{
lean_object* v___x_827_; 
if (v_isShared_796_ == 0)
{
lean_ctor_set(v___x_795_, 1, v_buckets_x27_815_);
lean_ctor_set(v___x_795_, 0, v_size_x27_813_);
v___x_827_ = v___x_795_;
goto v_reusejp_826_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v_size_x27_813_);
lean_ctor_set(v_reuseFailAlloc_828_, 1, v_buckets_x27_815_);
v___x_827_ = v_reuseFailAlloc_828_;
goto v_reusejp_826_;
}
v_reusejp_826_:
{
return v___x_827_;
}
}
}
else
{
lean_object* v___x_829_; lean_object* v_buckets_x27_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_834_; 
lean_inc(v_bkt_810_);
v___x_829_ = lean_box(0);
v_buckets_x27_830_ = lean_array_uset(v_buckets_793_, v___x_809_, v___x_829_);
v___x_831_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__3___redArg(v_a_790_, v_b_791_, v_bkt_810_);
v___x_832_ = lean_array_uset(v_buckets_x27_830_, v___x_809_, v___x_831_);
if (v_isShared_796_ == 0)
{
lean_ctor_set(v___x_795_, 1, v___x_832_);
v___x_834_ = v___x_795_;
goto v_reusejp_833_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v_size_792_);
lean_ctor_set(v_reuseFailAlloc_835_, 1, v___x_832_);
v___x_834_ = v_reuseFailAlloc_835_;
goto v_reusejp_833_;
}
v_reusejp_833_:
{
return v___x_834_;
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg(lean_object* v_m_837_, lean_object* v_a_838_){
_start:
{
lean_object* v_buckets_839_; lean_object* v___x_840_; uint64_t v___x_841_; uint64_t v___x_842_; uint64_t v___x_843_; uint64_t v_fold_844_; uint64_t v___x_845_; uint64_t v___x_846_; uint64_t v___x_847_; size_t v___x_848_; size_t v___x_849_; size_t v___x_850_; size_t v___x_851_; size_t v___x_852_; lean_object* v___x_853_; uint8_t v___x_854_; 
v_buckets_839_ = lean_ctor_get(v_m_837_, 1);
v___x_840_ = lean_array_get_size(v_buckets_839_);
v___x_841_ = l_Lean_Expr_hash(v_a_838_);
v___x_842_ = 32ULL;
v___x_843_ = lean_uint64_shift_right(v___x_841_, v___x_842_);
v_fold_844_ = lean_uint64_xor(v___x_841_, v___x_843_);
v___x_845_ = 16ULL;
v___x_846_ = lean_uint64_shift_right(v_fold_844_, v___x_845_);
v___x_847_ = lean_uint64_xor(v_fold_844_, v___x_846_);
v___x_848_ = lean_uint64_to_usize(v___x_847_);
v___x_849_ = lean_usize_of_nat(v___x_840_);
v___x_850_ = ((size_t)1ULL);
v___x_851_ = lean_usize_sub(v___x_849_, v___x_850_);
v___x_852_ = lean_usize_land(v___x_848_, v___x_851_);
v___x_853_ = lean_array_uget_borrowed(v_buckets_839_, v___x_852_);
v___x_854_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___redArg(v_a_838_, v___x_853_);
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg___boxed(lean_object* v_m_855_, lean_object* v_a_856_){
_start:
{
uint8_t v_res_857_; lean_object* v_r_858_; 
v_res_857_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg(v_m_855_, v_a_856_);
lean_dec_ref(v_a_856_);
lean_dec_ref(v_m_855_);
v_r_858_ = lean_box(v_res_857_);
return v_r_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert(lean_object* v_elems_859_, lean_object* v_elem_860_){
_start:
{
lean_object* v_elems_861_; lean_object* v_index_862_; lean_object* v_bv_863_; uint8_t v___x_864_; 
v_elems_861_ = lean_ctor_get(v_elems_859_, 0);
v_index_862_ = lean_ctor_get(v_elems_859_, 1);
v_bv_863_ = lean_ctor_get(v_elem_860_, 0);
lean_inc_ref(v_bv_863_);
v___x_864_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg(v_index_862_, v_bv_863_);
if (v___x_864_ == 0)
{
lean_object* v___x_866_; uint8_t v_isShared_867_; uint8_t v_isSharedCheck_874_; 
lean_inc_ref(v_index_862_);
lean_inc_ref(v_elems_861_);
v_isSharedCheck_874_ = !lean_is_exclusive(v_elems_859_);
if (v_isSharedCheck_874_ == 0)
{
lean_object* v_unused_875_; lean_object* v_unused_876_; 
v_unused_875_ = lean_ctor_get(v_elems_859_, 1);
lean_dec(v_unused_875_);
v_unused_876_ = lean_ctor_get(v_elems_859_, 0);
lean_dec(v_unused_876_);
v___x_866_ = v_elems_859_;
v_isShared_867_ = v_isSharedCheck_874_;
goto v_resetjp_865_;
}
else
{
lean_dec(v_elems_859_);
v___x_866_ = lean_box(0);
v_isShared_867_ = v_isSharedCheck_874_;
goto v_resetjp_865_;
}
v_resetjp_865_:
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_872_; 
lean_inc_ref(v_elems_861_);
v___x_868_ = lean_array_push(v_elems_861_, v_elem_860_);
v___x_869_ = lean_array_get_size(v_elems_861_);
lean_dec_ref(v_elems_861_);
v___x_870_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1___redArg(v_index_862_, v_bv_863_, v___x_869_);
if (v_isShared_867_ == 0)
{
lean_ctor_set(v___x_866_, 1, v___x_870_);
lean_ctor_set(v___x_866_, 0, v___x_868_);
v___x_872_ = v___x_866_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_873_; 
v_reuseFailAlloc_873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_873_, 0, v___x_868_);
lean_ctor_set(v_reuseFailAlloc_873_, 1, v___x_870_);
v___x_872_ = v_reuseFailAlloc_873_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
return v___x_872_;
}
}
}
else
{
lean_dec_ref(v_bv_863_);
lean_dec_ref(v_elem_860_);
return v_elems_859_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0(lean_object* v_00_u03b2_877_, lean_object* v_m_878_, lean_object* v_a_879_){
_start:
{
uint8_t v___x_880_; 
v___x_880_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg(v_m_878_, v_a_879_);
return v___x_880_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___boxed(lean_object* v_00_u03b2_881_, lean_object* v_m_882_, lean_object* v_a_883_){
_start:
{
uint8_t v_res_884_; lean_object* v_r_885_; 
v_res_884_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0(v_00_u03b2_881_, v_m_882_, v_a_883_);
lean_dec_ref(v_a_883_);
lean_dec_ref(v_m_882_);
v_r_885_ = lean_box(v_res_884_);
return v_r_885_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1(lean_object* v_00_u03b2_886_, lean_object* v_m_887_, lean_object* v_a_888_, lean_object* v_b_889_){
_start:
{
lean_object* v___x_890_; 
v___x_890_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1___redArg(v_m_887_, v_a_888_, v_b_889_);
return v___x_890_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0(lean_object* v_00_u03b2_891_, lean_object* v_a_892_, lean_object* v_x_893_){
_start:
{
uint8_t v___x_894_; 
v___x_894_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___redArg(v_a_892_, v_x_893_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_895_, lean_object* v_a_896_, lean_object* v_x_897_){
_start:
{
uint8_t v_res_898_; lean_object* v_r_899_; 
v_res_898_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0_spec__0(v_00_u03b2_895_, v_a_896_, v_x_897_);
lean_dec(v_x_897_);
lean_dec_ref(v_a_896_);
v_r_899_ = lean_box(v_res_898_);
return v_r_899_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2(lean_object* v_00_u03b2_900_, lean_object* v_data_901_){
_start:
{
lean_object* v___x_902_; 
v___x_902_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2___redArg(v_data_901_);
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__3(lean_object* v_00_u03b2_903_, lean_object* v_a_904_, lean_object* v_b_905_, lean_object* v_x_906_){
_start:
{
lean_object* v___x_907_; 
v___x_907_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__3___redArg(v_a_904_, v_b_905_, v_x_906_);
return v___x_907_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_908_, lean_object* v_i_909_, lean_object* v_source_910_, lean_object* v_target_911_){
_start:
{
lean_object* v___x_912_; 
v___x_912_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3___redArg(v_i_909_, v_source_910_, v_target_911_);
return v___x_912_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_913_, lean_object* v_x_914_, lean_object* v_x_915_){
_start:
{
lean_object* v___x_916_; 
v___x_916_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__1_spec__2_spec__3_spec__4___redArg(v_x_914_, v_x_915_);
return v___x_916_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_contains(lean_object* v_elems_917_, lean_object* v_elem_918_){
_start:
{
lean_object* v_index_919_; lean_object* v_bv_920_; uint8_t v___x_921_; 
v_index_919_ = lean_ctor_get(v_elems_917_, 1);
v_bv_920_ = lean_ctor_get(v_elem_918_, 0);
v___x_921_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg(v_index_919_, v_bv_920_);
return v___x_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_contains___boxed(lean_object* v_elems_922_, lean_object* v_elem_923_){
_start:
{
uint8_t v_res_924_; lean_object* v_r_925_; 
v_res_924_ = l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_contains(v_elems_922_, v_elem_923_);
lean_dec_ref(v_elem_923_);
lean_dec_ref(v_elems_922_);
v_r_925_ = lean_box(v_res_924_);
return v_r_925_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_get_x3f(lean_object* v_elems_926_, lean_object* v_bv_927_){
_start:
{
lean_object* v_elems_928_; lean_object* v_index_929_; lean_object* v___x_930_; 
v_elems_928_ = lean_ctor_get(v_elems_926_, 0);
v_index_929_ = lean_ctor_get(v_elems_926_, 1);
v___x_930_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_segmentOf_x3f_spec__0___redArg(v_index_929_, v_bv_927_);
if (!lean_is_scalar(v___x_930_))
{
lean_object* v_val_932_; lean_object* v___x_934_; uint8_t v_isShared_935_; uint8_t v_isSharedCheck_941_; 
v_val_932_ = lean_ctor_get(v___x_930_, 0);
v_isSharedCheck_941_ = !lean_is_exclusive(v___x_930_);
if (v_isSharedCheck_941_ == 0)
{
v___x_934_ = v___x_930_;
v_isShared_935_ = v_isSharedCheck_941_;
goto v_resetjp_933_;
}
else
{
lean_inc(v_val_932_);
lean_dec(v___x_930_);
v___x_934_ = lean_box(0);
v_isShared_935_ = v_isSharedCheck_941_;
goto v_resetjp_933_;
}
v_resetjp_933_:
{
lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_939_; 
v___x_936_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroducedElement_default;
v___x_937_ = lean_array_get_borrowed(v___x_936_, v_elems_928_, v_val_932_);
lean_dec(v_val_932_);
lean_inc(v___x_937_);
if (v_isShared_935_ == 0)
{
lean_ctor_set(v___x_934_, 0, v___x_937_);
v___x_939_ = v___x_934_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_940_; 
v_reuseFailAlloc_940_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_940_, 0, v___x_937_);
v___x_939_ = v_reuseFailAlloc_940_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
return v___x_939_;
}
}
}
else
{
lean_object* v___x_931_; 
v___x_931_ = lean_box(0);
return v___x_931_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_get_x3f___boxed(lean_object* v_elems_942_, lean_object* v_bv_943_){
_start:
{
lean_object* v_res_944_; 
v_res_944_ = l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_get_x3f(v_elems_942_, v_bv_943_);
lean_dec_ref(v_bv_943_);
lean_dec_ref(v_elems_942_);
return v_res_944_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___redArg(lean_object* v_a_945_, lean_object* v_x_946_){
_start:
{
if (!lean_is_scalar(v_x_946_))
{
lean_object* v_key_948_; lean_object* v_value_949_; lean_object* v_tail_950_; uint8_t v___x_951_; 
v_key_948_ = lean_ctor_get(v_x_946_, 0);
v_value_949_ = lean_ctor_get(v_x_946_, 1);
v_tail_950_ = lean_ctor_get(v_x_946_, 2);
v___x_951_ = lean_nat_dec_eq(v_key_948_, v_a_945_);
if (v___x_951_ == 0)
{
v_x_946_ = v_tail_950_;
goto _start;
}
else
{
lean_object* v___x_953_; 
lean_inc(v_value_949_);
v___x_953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_953_, 0, v_value_949_);
return v___x_953_;
}
}
else
{
lean_object* v___x_947_; 
v___x_947_ = lean_box(0);
return v___x_947_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___redArg___boxed(lean_object* v_a_954_, lean_object* v_x_955_){
_start:
{
lean_object* v_res_956_; 
v_res_956_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___redArg(v_a_954_, v_x_955_);
lean_dec(v_x_955_);
lean_dec(v_a_954_);
return v_res_956_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___redArg(lean_object* v_m_957_, lean_object* v_a_958_){
_start:
{
lean_object* v_buckets_959_; lean_object* v___x_960_; uint64_t v___x_961_; uint64_t v___x_962_; uint64_t v___x_963_; uint64_t v_fold_964_; uint64_t v___x_965_; uint64_t v___x_966_; uint64_t v___x_967_; size_t v___x_968_; size_t v___x_969_; size_t v___x_970_; size_t v___x_971_; size_t v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; 
v_buckets_959_ = lean_ctor_get(v_m_957_, 1);
v___x_960_ = lean_array_get_size(v_buckets_959_);
v___x_961_ = lean_uint64_of_nat(v_a_958_);
v___x_962_ = 32ULL;
v___x_963_ = lean_uint64_shift_right(v___x_961_, v___x_962_);
v_fold_964_ = lean_uint64_xor(v___x_961_, v___x_963_);
v___x_965_ = 16ULL;
v___x_966_ = lean_uint64_shift_right(v_fold_964_, v___x_965_);
v___x_967_ = lean_uint64_xor(v_fold_964_, v___x_966_);
v___x_968_ = lean_uint64_to_usize(v___x_967_);
v___x_969_ = lean_usize_of_nat(v___x_960_);
v___x_970_ = ((size_t)1ULL);
v___x_971_ = lean_usize_sub(v___x_969_, v___x_970_);
v___x_972_ = lean_usize_land(v___x_968_, v___x_971_);
v___x_973_ = lean_array_uget_borrowed(v_buckets_959_, v___x_972_);
v___x_974_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___redArg(v_a_958_, v___x_973_);
return v___x_974_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___redArg___boxed(lean_object* v_m_975_, lean_object* v_a_976_){
_start:
{
lean_object* v_res_977_; 
v_res_977_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___redArg(v_m_975_, v_a_976_);
lean_dec(v_a_976_);
lean_dec_ref(v_m_975_);
return v_res_977_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Tactic_BVDecide_EPR_isIntroduced(lean_object* v_introduced_978_, lean_object* v_sort_979_, lean_object* v_bv_980_){
_start:
{
lean_object* v___x_981_; 
v___x_981_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___redArg(v_introduced_978_, v_sort_979_);
if (!lean_is_scalar(v___x_981_))
{
lean_object* v_val_983_; lean_object* v_index_984_; uint8_t v___x_985_; 
v_val_983_ = lean_ctor_get(v___x_981_, 0);
lean_inc(v_val_983_);
lean_dec_ref_known(v___x_981_, 1);
v_index_984_ = lean_ctor_get(v_val_983_, 1);
lean_inc_ref(v_index_984_);
lean_dec(v_val_983_);
v___x_985_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_insert_spec__0___redArg(v_index_984_, v_bv_980_);
lean_dec_ref(v_index_984_);
return v___x_985_;
}
else
{
uint8_t v___x_982_; 
v___x_982_ = 0;
return v___x_982_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_isIntroduced___boxed(lean_object* v_introduced_986_, lean_object* v_sort_987_, lean_object* v_bv_988_){
_start:
{
uint8_t v_res_989_; lean_object* v_r_990_; 
v_res_989_ = l_Lean_Meta_Tactic_BVDecide_EPR_isIntroduced(v_introduced_986_, v_sort_987_, v_bv_988_);
lean_dec_ref(v_bv_988_);
lean_dec(v_sort_987_);
lean_dec_ref(v_introduced_986_);
v_r_990_ = lean_box(v_res_989_);
return v_r_990_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0(lean_object* v_00_u03b2_991_, lean_object* v_m_992_, lean_object* v_a_993_){
_start:
{
lean_object* v___x_994_; 
v___x_994_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___redArg(v_m_992_, v_a_993_);
return v___x_994_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___boxed(lean_object* v_00_u03b2_995_, lean_object* v_m_996_, lean_object* v_a_997_){
_start:
{
lean_object* v_res_998_; 
v_res_998_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0(v_00_u03b2_995_, v_m_996_, v_a_997_);
lean_dec(v_a_997_);
lean_dec_ref(v_m_996_);
return v_res_998_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0(lean_object* v_00_u03b2_999_, lean_object* v_a_1000_, lean_object* v_x_1001_){
_start:
{
lean_object* v___x_1002_; 
v___x_1002_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___redArg(v_a_1000_, v_x_1001_);
return v___x_1002_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1003_, lean_object* v_a_1004_, lean_object* v_x_1005_){
_start:
{
lean_object* v_res_1006_; 
v_res_1006_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0_spec__0(v_00_u03b2_1003_, v_a_1004_, v_x_1005_);
lean_dec(v_x_1005_);
lean_dec(v_a_1004_);
return v_res_1006_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_displayIntroduced(lean_object* v_introduced_1007_, lean_object* v_sort_1008_, lean_object* v_bv_1009_){
_start:
{
lean_object* v___x_1010_; 
v___x_1010_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Tactic_BVDecide_EPR_isIntroduced_spec__0___redArg(v_introduced_1007_, v_sort_1008_);
if (!lean_is_scalar(v___x_1010_))
{
lean_object* v_val_1011_; lean_object* v___x_1012_; 
v_val_1011_ = lean_ctor_get(v___x_1010_, 0);
lean_inc(v_val_1011_);
lean_dec_ref_known(v___x_1010_, 1);
v___x_1012_ = l_Lean_Meta_Tactic_BVDecide_EPR_IntroducedElements_get_x3f(v_val_1011_, v_bv_1009_);
lean_dec(v_val_1011_);
if (!lean_is_scalar(v___x_1012_))
{
lean_object* v_val_1013_; lean_object* v_display_1014_; 
v_val_1013_ = lean_ctor_get(v___x_1012_, 0);
lean_inc(v_val_1013_);
lean_dec_ref_known(v___x_1012_, 1);
v_display_1014_ = lean_ctor_get(v_val_1013_, 2);
lean_inc_ref(v_display_1014_);
lean_dec(v_val_1013_);
return v_display_1014_;
}
else
{
lean_inc_ref(v_bv_1009_);
return v_bv_1009_;
}
}
else
{
lean_inc_ref(v_bv_1009_);
return v_bv_1009_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_displayIntroduced___boxed(lean_object* v_introduced_1015_, lean_object* v_sort_1016_, lean_object* v_bv_1017_){
_start:
{
lean_object* v_res_1018_; 
v_res_1018_ = l_Lean_Meta_Tactic_BVDecide_EPR_displayIntroduced(v_introduced_1015_, v_sort_1016_, v_bv_1017_);
lean_dec_ref(v_bv_1017_);
lean_dec(v_sort_1016_);
lean_dec_ref(v_introduced_1015_);
return v_res_1018_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default___closed__0(void){
_start:
{
lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; 
v___x_1019_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_1020_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedPredInfo_default));
v___x_1021_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1021_, 0, v___x_1020_);
lean_ctor_set(v___x_1021_, 1, v___x_1019_);
lean_ctor_set(v___x_1021_, 2, v___x_1019_);
return v___x_1021_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default(void){
_start:
{
lean_object* v___x_1022_; 
v___x_1022_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default___closed__0, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default___closed__0);
return v___x_1022_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo(void){
_start:
{
lean_object* v___x_1023_; 
v___x_1023_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvPredInfo_default;
return v___x_1023_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default___closed__0(void){
_start:
{
lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; 
v___x_1024_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedSortInfo_default___closed__2);
v___x_1025_ = lean_unsigned_to_nat(0u);
v___x_1026_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1025_);
lean_ctor_set(v___x_1026_, 1, v___x_1024_);
lean_ctor_set(v___x_1026_, 2, v___x_1024_);
return v___x_1026_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default(void){
_start:
{
lean_object* v___x_1027_; 
v___x_1027_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default___closed__0, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default___closed__0);
return v___x_1027_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate(void){
_start:
{
lean_object* v___x_1028_; 
v___x_1028_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedIntroductionTemplate_default;
return v___x_1028_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__1(size_t v_sz_1029_, size_t v_i_1030_, lean_object* v_bs_1031_){
_start:
{
uint8_t v___x_1032_; 
v___x_1032_ = lean_usize_dec_lt(v_i_1030_, v_sz_1029_);
if (v___x_1032_ == 0)
{
return v_bs_1031_;
}
else
{
lean_object* v_v_1033_; lean_object* v_imageProof_1034_; lean_object* v___x_1035_; lean_object* v_bs_x27_1036_; size_t v___x_1037_; size_t v___x_1038_; lean_object* v___x_1039_; 
v_v_1033_ = lean_array_uget_borrowed(v_bs_1031_, v_i_1030_);
v_imageProof_1034_ = lean_ctor_get(v_v_1033_, 1);
lean_inc_ref(v_imageProof_1034_);
v___x_1035_ = lean_unsigned_to_nat(0u);
v_bs_x27_1036_ = lean_array_uset(v_bs_1031_, v_i_1030_, v___x_1035_);
v___x_1037_ = ((size_t)1ULL);
v___x_1038_ = lean_usize_add(v_i_1030_, v___x_1037_);
v___x_1039_ = lean_array_uset(v_bs_x27_1036_, v_i_1030_, v_imageProof_1034_);
v_i_1030_ = v___x_1038_;
v_bs_1031_ = v___x_1039_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__1___boxed(lean_object* v_sz_1041_, lean_object* v_i_1042_, lean_object* v_bs_1043_){
_start:
{
size_t v_sz_boxed_1044_; size_t v_i_boxed_1045_; lean_object* v_res_1046_; 
v_sz_boxed_1044_ = lean_unbox_usize(v_sz_1041_);
lean_dec(v_sz_1041_);
v_i_boxed_1045_ = lean_unbox_usize(v_i_1042_);
lean_dec(v_i_1042_);
v_res_1046_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__1(v_sz_boxed_1044_, v_i_boxed_1045_, v_bs_1043_);
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__0(size_t v_sz_1047_, size_t v_i_1048_, lean_object* v_bs_1049_){
_start:
{
uint8_t v___x_1050_; 
v___x_1050_ = lean_usize_dec_lt(v_i_1048_, v_sz_1047_);
if (v___x_1050_ == 0)
{
return v_bs_1049_;
}
else
{
lean_object* v_v_1051_; lean_object* v_bv_1052_; lean_object* v___x_1053_; lean_object* v_bs_x27_1054_; size_t v___x_1055_; size_t v___x_1056_; lean_object* v___x_1057_; 
v_v_1051_ = lean_array_uget_borrowed(v_bs_1049_, v_i_1048_);
v_bv_1052_ = lean_ctor_get(v_v_1051_, 0);
lean_inc_ref(v_bv_1052_);
v___x_1053_ = lean_unsigned_to_nat(0u);
v_bs_x27_1054_ = lean_array_uset(v_bs_1049_, v_i_1048_, v___x_1053_);
v___x_1055_ = ((size_t)1ULL);
v___x_1056_ = lean_usize_add(v_i_1048_, v___x_1055_);
v___x_1057_ = lean_array_uset(v_bs_x27_1054_, v_i_1048_, v_bv_1052_);
v_i_1048_ = v___x_1056_;
v_bs_1049_ = v___x_1057_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__0___boxed(lean_object* v_sz_1059_, lean_object* v_i_1060_, lean_object* v_bs_1061_){
_start:
{
size_t v_sz_boxed_1062_; size_t v_i_boxed_1063_; lean_object* v_res_1064_; 
v_sz_boxed_1062_ = lean_unbox_usize(v_sz_1059_);
lean_dec(v_sz_1059_);
v_i_boxed_1063_ = lean_unbox_usize(v_i_1060_);
lean_dec(v_i_1060_);
v_res_1064_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__0(v_sz_boxed_1062_, v_i_boxed_1063_, v_bs_1061_);
return v_res_1064_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate(lean_object* v_template_1065_, lean_object* v_args_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_){
_start:
{
lean_object* v_bv_1074_; lean_object* v_imageProof_1075_; lean_object* v___x_1077_; uint8_t v_isShared_1078_; uint8_t v_isSharedCheck_1093_; 
v_bv_1074_ = lean_ctor_get(v_template_1065_, 1);
v_imageProof_1075_ = lean_ctor_get(v_template_1065_, 2);
v_isSharedCheck_1093_ = !lean_is_exclusive(v_template_1065_);
if (v_isSharedCheck_1093_ == 0)
{
lean_object* v_unused_1094_; 
v_unused_1094_ = lean_ctor_get(v_template_1065_, 0);
lean_dec(v_unused_1094_);
v___x_1077_ = v_template_1065_;
v_isShared_1078_ = v_isSharedCheck_1093_;
goto v_resetjp_1076_;
}
else
{
lean_inc(v_imageProof_1075_);
lean_inc(v_bv_1074_);
lean_dec(v_template_1065_);
v___x_1077_ = lean_box(0);
v_isShared_1078_ = v_isSharedCheck_1093_;
goto v_resetjp_1076_;
}
v_resetjp_1076_:
{
size_t v_sz_1079_; size_t v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___y_1083_; uint8_t v___y_1084_; 
v_sz_1079_ = lean_array_size(v_args_1066_);
v___x_1080_ = ((size_t)0ULL);
lean_inc_ref(v_args_1066_);
v___x_1081_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__0(v_sz_1079_, v___x_1080_, v_args_1066_);
lean_inc_ref(v___x_1081_);
v___x_1082_ = l_Lean_Expr_beta(v_bv_1074_, v___x_1081_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_1082_, v_a_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_, v_a_1072_);
v___y_1083_ = _res.v0;
v___y_1084_ = _res.v1;
}
if (v___y_1084_ == 0)
{
lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1089_; 
v___x_1085_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate_spec__1(v_sz_1079_, v___x_1080_, v_args_1066_);
v___x_1086_ = l_Array_append___redArg(v___x_1081_, v___x_1085_);
lean_dec_ref(v___x_1085_);
v___x_1087_ = l_Lean_Expr_beta(v_imageProof_1075_, v___x_1086_);
lean_inc(v___y_1083_);
if (v_isShared_1078_ == 0)
{
lean_ctor_set(v___x_1077_, 2, v___y_1083_);
lean_ctor_set(v___x_1077_, 1, v___x_1087_);
lean_ctor_set(v___x_1077_, 0, v___y_1083_);
v___x_1089_ = v___x_1077_;
goto v_reusejp_1088_;
}
else
{
lean_object* v_reuseFailAlloc_1091_; 
v_reuseFailAlloc_1091_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1091_, 0, v___y_1083_);
lean_ctor_set(v_reuseFailAlloc_1091_, 1, v___x_1087_);
lean_ctor_set(v_reuseFailAlloc_1091_, 2, v___y_1083_);
v___x_1089_ = v_reuseFailAlloc_1091_;
goto v_reusejp_1088_;
}
v_reusejp_1088_:
{
uint8_t v_tag_1090_; 
v_tag_1090_ = 0;
struct lean_results_1 _res = {v___x_1089_, v_tag_1090_};
return _res;
}
}
else
{
uint8_t v_tag_1092_; 
lean_dec_ref(v___x_1081_);
lean_del_object(v___x_1077_);
lean_dec_ref(v_imageProof_1075_);
lean_dec_ref(v_args_1066_);
v_tag_1092_ = 1;
struct lean_results_1 _res = {v___y_1083_, v_tag_1092_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate___boxed(lean_object* v_template_1095_, lean_object* v_args_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_){
_start:
{
lean_object* v_res_1104_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_EPR_IntroductionTemplate_instantiate(v_template_1095_, v_args_1096_, v_a_1097_, v_a_1098_, v_a_1099_, v_a_1100_, v_a_1101_, v_a_1102_);
v_res_1104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1104_, 0, _res.v0);
}
lean_dec(v_a_1102_);
lean_dec_ref(v_a_1101_);
lean_dec(v_a_1100_);
lean_dec_ref(v_a_1099_);
lean_dec(v_a_1098_);
lean_dec_ref(v_a_1097_);
return v_res_1104_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__1(void){
_start:
{
lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v___x_1107_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__0));
v___x_1108_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedQuantifiedFact_default;
v___x_1109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1109_, 0, v___x_1108_);
lean_ctor_set(v___x_1109_, 1, v___x_1107_);
return v___x_1109_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default(void){
_start:
{
lean_object* v___x_1110_; 
v___x_1110_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default___closed__1);
return v___x_1110_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact(void){
_start:
{
lean_object* v___x_1111_; 
v___x_1111_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedBvQuantifiedFact_default;
return v___x_1111_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__2(void){
_start:
{
lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; 
v___x_1114_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__1));
v___x_1115_ = lean_unsigned_to_nat(2u);
v___x_1116_ = lean_unsigned_to_nat(529u);
v___x_1117_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__0));
v___x_1118_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof___closed__0));
v___x_1119_ = l_mkPanicMessageWithDecl(v___x_1118_, v___x_1117_, v___x_1116_, v___x_1115_, v___x_1114_);
return v___x_1119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody(lean_object* v_fact_1120_, lean_object* v_args_1121_){
_start:
{
lean_object* v_toQuantifiedFact_1122_; lean_object* v_hyp_1123_; lean_object* v_boundSorts_1124_; lean_object* v_type_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v_type_1128_; lean_object* v_body_1129_; uint8_t v___x_1130_; 
v_toQuantifiedFact_1122_ = lean_ctor_get(v_fact_1120_, 0);
v_hyp_1123_ = lean_ctor_get(v_toQuantifiedFact_1122_, 0);
v_boundSorts_1124_ = lean_ctor_get(v_toQuantifiedFact_1122_, 1);
v_type_1125_ = lean_ctor_get(v_hyp_1123_, 1);
v___x_1126_ = lean_array_get_size(v_boundSorts_1124_);
v___x_1127_ = l_Lean_Expr_getForallBodyMaxDepth(v___x_1126_, v_type_1125_);
v_type_1128_ = lean_expr_instantiate_rev(v___x_1127_, v_args_1121_);
lean_dec_ref(v___x_1127_);
v_body_1129_ = l_Lean_Expr_getForallBodyMaxDepth(v___x_1126_, v_type_1128_);
lean_dec_ref(v_type_1128_);
v___x_1130_ = l_Lean_Expr_hasLooseBVars(v_body_1129_);
if (v___x_1130_ == 0)
{
return v_body_1129_;
}
else
{
lean_object* v___x_1131_; lean_object* v___x_1132_; 
lean_dec_ref(v_body_1129_);
v___x_1131_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__2, &l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__2_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___closed__2);
v___x_1132_ = l_panic___at___00Lean_Meta_Tactic_BVDecide_EPR_BvSortInfo_mkMemProof_spec__0(v___x_1131_);
return v___x_1132_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody___boxed(lean_object* v_fact_1133_, lean_object* v_args_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l_Lean_Meta_Tactic_BVDecide_EPR_BvQuantifiedFact_instantiateBody(v_fact_1133_, v_args_1134_);
lean_dec_ref(v_args_1134_);
lean_dec_ref(v_fact_1133_);
return v_res_1135_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default___closed__0(void){
_start:
{
lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; 
v___x_1136_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__2));
v___x_1137_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__1, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprProblem_default___closed__1);
v___x_1138_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1137_);
lean_ctor_set(v___x_1138_, 1, v___x_1137_);
lean_ctor_set(v___x_1138_, 2, v___x_1137_);
lean_ctor_set(v___x_1138_, 3, v___x_1137_);
lean_ctor_set(v___x_1138_, 4, v___x_1136_);
lean_ctor_set(v___x_1138_, 5, v___x_1136_);
lean_ctor_set(v___x_1138_, 6, v___x_1137_);
return v___x_1138_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default(void){
_start:
{
lean_object* v___x_1139_; 
v___x_1139_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default___closed__0, &l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default___closed__0);
return v___x_1139_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem(void){
_start:
{
lean_object* v___x_1140_; 
v___x_1140_ = l_Lean_Meta_Tactic_BVDecide_EPR_instInhabitedEprBvProblem_default;
return v___x_1140_;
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
