// Lean compiler output
// Module: Std.Tactic.BVDecide.Bitblast.BVExpr.Basic
// Imports: public import Init.Data.String.Basic public import Init.Data.Hashable public import Init.Data.RArray public import Init.Data.ToString.Macro import Init.Data.BitVec.Lemmas import Init.Omega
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
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_RArray_getImpl___redArg(lean_object*, lean_object*);
lean_object* l_BitVec_setWidth(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_extractLsb_x27___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_land(lean_object*, lean_object*);
lean_object* lean_nat_lor(lean_object*, lean_object*);
lean_object* lean_nat_lxor(lean_object*, lean_object*);
lean_object* l_BitVec_add(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_mul(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_BitVec_not(lean_object*, lean_object*);
lean_object* l_BitVec_rotateLeft(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_rotateRight(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_sshiftRight(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_reverse(lean_object*, lean_object*);
lean_object* l_BitVec_clzFast(lean_object*, lean_object*);
lean_object* l_BitVec_cpop(lean_object*, lean_object*);
lean_object* l_BitVec_append___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_replicate(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_shiftLeft(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t l_Nat_testBit(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_BitVec_repr(lean_object*, lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_BitVec_hash(lean_object*, lean_object*);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVBit_hash(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVBit_hash___boxed(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_instHashableBVBit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_instHashableBVBit_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_instHashableBVBit___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_instHashableBVBit___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_instHashableBVBit = (const lean_object*)&l_Std_Tactic_BVDecide_instHashableBVBit___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVBit_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVBit_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVBit(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVBit___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Tactic_BVDecide_instReprBVBit_repr_spec__0(lean_object*);
static const lean_string_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__0_value;
static const lean_string_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "var"};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__1 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__1_value;
static const lean_ctor_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__1_value)}};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__2 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__2_value;
static const lean_ctor_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__2_value)}};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__3 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__3_value;
static const lean_string_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__4 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__4_value;
static const lean_ctor_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__4_value)}};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__5 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__5_value;
static const lean_ctor_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__3_value),((lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__6 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__6_value;
static lean_once_cell_t l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__7;
static const lean_string_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__8 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__8_value;
static const lean_ctor_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__8_value)}};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__9 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__9_value;
static const lean_string_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "w"};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__10 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__10_value;
static const lean_ctor_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__10_value)}};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__11 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__11_value;
static lean_once_cell_t l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__12;
static const lean_string_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "idx"};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__13 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__13_value;
static const lean_ctor_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__13_value)}};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__14 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__14_value;
static const lean_string_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__15 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__15_value;
static lean_once_cell_t l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__16;
static lean_once_cell_t l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__17;
static const lean_ctor_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__0_value)}};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__18 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__18_value;
static const lean_ctor_object l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__15_value)}};
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__19 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__19_value;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_instReprBVBit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_instReprBVBit_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_instReprBVBit___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_instReprBVBit = (const lean_object*)&l_Std_Tactic_BVDecide_instReprBVBit___closed__0_value;
static const lean_string_object l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__0_value;
static const lean_string_object l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__1 = (const lean_object*)&l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__1_value;
static const lean_string_object l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__2 = (const lean_object*)&l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instToStringBVBit___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_instToStringBVBit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_instToStringBVBit___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_instToStringBVBit___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_instToStringBVBit = (const lean_object*)&l_Std_Tactic_BVDecide_instToStringBVBit___closed__0_value;
static const lean_ctor_object l_Std_Tactic_BVDecide_instInhabitedBVBit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Tactic_BVDecide_instInhabitedBVBit___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_instInhabitedBVBit___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_instInhabitedBVBit = (const lean_object*)&l_Std_Tactic_BVDecide_instInhabitedBVBit___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_and_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_and_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_and_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_and_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_or_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_or_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_or_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_or_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_xor_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_xor_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_xor_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_xor_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_add_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_add_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_add_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_add_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_mul_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_mul_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_mul_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_mul_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_udiv_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_udiv_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_udiv_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_udiv_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_umod_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_umod_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_umod_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_umod_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVBinOp_hash(uint8_t);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVBinOp_hash___boxed(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_instHashableBVBinOp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_instHashableBVBinOp_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_instHashableBVBinOp___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_instHashableBVBinOp___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_instHashableBVBinOp = (const lean_object*)&l_Std_Tactic_BVDecide_instHashableBVBinOp___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVBinOp_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVBinOp(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVBinOp___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Tactic_BVDecide_BVBinOp_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "&&"};
static const lean_object* l_Std_Tactic_BVDecide_BVBinOp_toString___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVBinOp_toString___closed__0_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVBinOp_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "||"};
static const lean_object* l_Std_Tactic_BVDecide_BVBinOp_toString___closed__1 = (const lean_object*)&l_Std_Tactic_BVDecide_BVBinOp_toString___closed__1_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVBinOp_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "^"};
static const lean_object* l_Std_Tactic_BVDecide_BVBinOp_toString___closed__2 = (const lean_object*)&l_Std_Tactic_BVDecide_BVBinOp_toString___closed__2_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVBinOp_toString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "+"};
static const lean_object* l_Std_Tactic_BVDecide_BVBinOp_toString___closed__3 = (const lean_object*)&l_Std_Tactic_BVDecide_BVBinOp_toString___closed__3_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVBinOp_toString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "*"};
static const lean_object* l_Std_Tactic_BVDecide_BVBinOp_toString___closed__4 = (const lean_object*)&l_Std_Tactic_BVDecide_BVBinOp_toString___closed__4_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVBinOp_toString___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "/ᵤ"};
static const lean_object* l_Std_Tactic_BVDecide_BVBinOp_toString___closed__5 = (const lean_object*)&l_Std_Tactic_BVDecide_BVBinOp_toString___closed__5_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVBinOp_toString___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "%ᵤ"};
static const lean_object* l_Std_Tactic_BVDecide_BVBinOp_toString___closed__6 = (const lean_object*)&l_Std_Tactic_BVDecide_BVBinOp_toString___closed__6_value;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_toString(uint8_t);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_toString___boxed(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_BVBinOp_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_BVBinOp_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_BVBinOp_instToString___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVBinOp_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_BVBinOp_instToString = (const lean_object*)&l_Std_Tactic_BVDecide_BVBinOp_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_eval(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_eval___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_not_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_not_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_rotateLeft_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_rotateLeft_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_rotateRight_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_rotateRight_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_arithShiftRightConst_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_arithShiftRightConst_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_reverse_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_reverse_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_clz_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_clz_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_cpop_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_cpop_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVUnOp_hash(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVUnOp_hash___boxed(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_instHashableBVUnOp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_instHashableBVUnOp_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_instHashableBVUnOp___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_instHashableBVUnOp___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_instHashableBVUnOp = (const lean_object*)&l_Std_Tactic_BVDecide_instHashableBVUnOp___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVUnOp_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVUnOp_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVUnOp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVUnOp___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Tactic_BVDecide_BVUnOp_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "~"};
static const lean_object* l_Std_Tactic_BVDecide_BVUnOp_toString___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVUnOp_toString___closed__0_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVUnOp_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "rotL "};
static const lean_object* l_Std_Tactic_BVDecide_BVUnOp_toString___closed__1 = (const lean_object*)&l_Std_Tactic_BVDecide_BVUnOp_toString___closed__1_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVUnOp_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "rotR "};
static const lean_object* l_Std_Tactic_BVDecide_BVUnOp_toString___closed__2 = (const lean_object*)&l_Std_Tactic_BVDecide_BVUnOp_toString___closed__2_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVUnOp_toString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = ">>a "};
static const lean_object* l_Std_Tactic_BVDecide_BVUnOp_toString___closed__3 = (const lean_object*)&l_Std_Tactic_BVDecide_BVUnOp_toString___closed__3_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVUnOp_toString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rev"};
static const lean_object* l_Std_Tactic_BVDecide_BVUnOp_toString___closed__4 = (const lean_object*)&l_Std_Tactic_BVDecide_BVUnOp_toString___closed__4_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVUnOp_toString___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "clz"};
static const lean_object* l_Std_Tactic_BVDecide_BVUnOp_toString___closed__5 = (const lean_object*)&l_Std_Tactic_BVDecide_BVUnOp_toString___closed__5_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVUnOp_toString___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cpop"};
static const lean_object* l_Std_Tactic_BVDecide_BVUnOp_toString___closed__6 = (const lean_object*)&l_Std_Tactic_BVDecide_BVUnOp_toString___closed__6_value;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_toString(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_toString___boxed(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_BVUnOp_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_BVUnOp_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_BVUnOp_instToString___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVUnOp_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_BVUnOp_instToString = (const lean_object*)&l_Std_Tactic_BVDecide_BVUnOp_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_eval(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_eval___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_var_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_var_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_var_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_const_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_const_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_const_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_extract_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_extract_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_extract_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_un_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_un_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_un_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftLeft_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftLeft_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftLeft_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftRight_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftRight_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftRight_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_arithShiftRight_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_arithShiftRight_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_arithShiftRight_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_casesOn___override___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_casesOn___override(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_casesOn___override___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_var___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_const___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_extract___override(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin___override(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin___override___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_un___override(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append___override(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate___override(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVExpr_hashCode___override___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_hashCode___override___redArg___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVExpr_hashCode___override(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_hashCode___override___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg();
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_decEq___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVExpr_decEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_decEq___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Tactic_BVDecide_BVExpr_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Std_Tactic_BVDecide_BVExpr_toString___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_toString___closed__0_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVExpr_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Std_Tactic_BVDecide_BVExpr_toString___closed__1 = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_toString___closed__1_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVExpr_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Std_Tactic_BVDecide_BVExpr_toString___closed__2 = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_toString___closed__2_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVExpr_toString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Std_Tactic_BVDecide_BVExpr_toString___closed__3 = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_toString___closed__3_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVExpr_toString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " ++ "};
static const lean_object* l_Std_Tactic_BVDecide_BVExpr_toString___closed__4 = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_toString___closed__4_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVExpr_toString___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "(replicate "};
static const lean_object* l_Std_Tactic_BVDecide_BVExpr_toString___closed__5 = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_toString___closed__5_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVExpr_toString___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " << "};
static const lean_object* l_Std_Tactic_BVDecide_BVExpr_toString___closed__6 = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_toString___closed__6_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVExpr_toString___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " >> "};
static const lean_object* l_Std_Tactic_BVDecide_BVExpr_toString___closed__7 = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_toString___closed__7_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVExpr_toString___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " >>a "};
static const lean_object* l_Std_Tactic_BVDecide_BVExpr_toString___closed__8 = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_toString___closed__8_value;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_toString(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_toString___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instToString(lean_object*);
static const lean_ctor_object l_Std_Tactic_BVDecide_BVExpr_instInhabitedPackedBitVec_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Tactic_BVDecide_BVExpr_instInhabitedPackedBitVec_default___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_instInhabitedPackedBitVec_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_BVExpr_instInhabitedPackedBitVec_default = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_instInhabitedPackedBitVec_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_BVExpr_instInhabitedPackedBitVec = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_instInhabitedPackedBitVec_default___closed__0_value;
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec_hash(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec_hash___boxed(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec = (const lean_object*)&l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_Assignment_get(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_Assignment_get___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_eval(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_eval___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_toString_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_toString_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eq_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eq_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eq_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eq_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ult_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ult_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ult_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ult_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVBinPred_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVBinPred(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVBinPred___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVBinPred_hash(uint8_t);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVBinPred_hash___boxed(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_instHashableBVBinPred___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_instHashableBVBinPred_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_instHashableBVBinPred___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_instHashableBVBinPred___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_instHashableBVBinPred = (const lean_object*)&l_Std_Tactic_BVDecide_instHashableBVBinPred___closed__0_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVBinPred_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "=="};
static const lean_object* l_Std_Tactic_BVDecide_BVBinPred_toString___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVBinPred_toString___closed__0_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVBinPred_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "<u"};
static const lean_object* l_Std_Tactic_BVDecide_BVBinPred_toString___closed__1 = (const lean_object*)&l_Std_Tactic_BVDecide_BVBinPred_toString___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_toString(uint8_t);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_toString___boxed(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_BVBinPred_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_BVBinPred_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_BVBinPred_instToString___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVBinPred_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_BVBinPred_instToString = (const lean_object*)&l_Std_Tactic_BVDecide_BVBinPred_instToString___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVBinPred_eval___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eval___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVBinPred_eval(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eval___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_bin_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_bin_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_getLsbD_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_getLsbD_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVPred_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVPred_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVPred(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVPred___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVPred_hash(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVPred_hash___boxed(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_instHashableBVPred___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_instHashableBVPred_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_instHashableBVPred___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_instHashableBVPred___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_instHashableBVPred = (const lean_object*)&l_Std_Tactic_BVDecide_instHashableBVPred___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_toString(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_BVPred_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_BVPred_toString, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_BVPred_instToString___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVPred_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_BVPred_instToString = (const lean_object*)&l_Std_Tactic_BVDecide_BVPred_instToString___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVPred_eval(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_eval___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_eq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ult(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_and_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_and_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_and_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_and_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_xor_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_xor_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_xor_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_xor_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_beq_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_beq_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_beq_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_beq_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_or_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_or_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_or_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_or_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_Gate_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqGate(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqGate___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableGate_hash(uint8_t);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableGate_hash___boxed(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_instHashableGate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_instHashableGate_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_instHashableGate___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_instHashableGate___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_instHashableGate = (const lean_object*)&l_Std_Tactic_BVDecide_instHashableGate___closed__0_value;
static const lean_string_object l_Std_Tactic_BVDecide_Gate_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "^^"};
static const lean_object* l_Std_Tactic_BVDecide_Gate_toString___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_Gate_toString___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_toString(uint8_t);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_toString___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_Gate_eval(uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_eval___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_literal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_literal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_const_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_const_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_not_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_not_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_gate_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_gate_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ite_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ite_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_casesOn___override___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_casesOn___override(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_literal___override(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(uint8_t);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_const___override___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_not___override(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ite___override(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVLogicalExpr_hashCode___override(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_hashCode___override___boxed(lean_object*);
static lean_once_cell_t l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr;
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable = (const lean_object*)&l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___closed__0_value;
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_decEq___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__0_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__1 = (const lean_object*)&l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__1_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "!"};
static const lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__2 = (const lean_object*)&l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__2_value;
static const lean_string_object l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "(if "};
static const lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__3 = (const lean_object*)&l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_toString(lean_object*);
static const lean_closure_object l_Std_Tactic_BVDecide_BVLogicalExpr_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Tactic_BVDecide_BVLogicalExpr_toString, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_instToString___closed__0 = (const lean_object*)&l_Std_Tactic_BVDecide_BVLogicalExpr_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_instToString = (const lean_object*)&l_Std_Tactic_BVDecide_BVLogicalExpr_instToString___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVLogicalExpr_eval(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_eval___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_Gate_toString_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_Gate_toString_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_Gate_toString_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_Gate_toString_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_false;
static lean_once_cell_t l_Std_Tactic_BVDecide_BVLogicalExpr_true___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_true___closed__0;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_true;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_and(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_xor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_or(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVBit_hash(lean_object* v_x_1_){
_start:
{
lean_object* v_var_2_; lean_object* v_w_3_; lean_object* v_idx_4_; uint64_t v___x_5_; uint64_t v___x_6_; uint64_t v___x_7_; uint64_t v___x_8_; uint64_t v___x_9_; uint64_t v___x_10_; uint64_t v___x_11_; 
v_var_2_ = lean_ctor_get(v_x_1_, 0);
v_w_3_ = lean_ctor_get(v_x_1_, 1);
v_idx_4_ = lean_ctor_get(v_x_1_, 2);
v___x_5_ = 0ULL;
v___x_6_ = lean_uint64_of_nat(v_var_2_);
v___x_7_ = lean_uint64_mix_hash(v___x_5_, v___x_6_);
v___x_8_ = lean_uint64_of_nat(v_w_3_);
v___x_9_ = lean_uint64_mix_hash(v___x_7_, v___x_8_);
v___x_10_ = lean_uint64_of_nat(v_idx_4_);
v___x_11_ = lean_uint64_mix_hash(v___x_9_, v___x_10_);
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVBit_hash___boxed(lean_object* v_x_12_){
_start:
{
uint64_t v_res_13_; lean_object* v_r_14_; 
v_res_13_ = l_Std_Tactic_BVDecide_instHashableBVBit_hash(v_x_12_);
lean_dec_ref(v_x_12_);
v_r_14_ = lean_box_uint64(v_res_13_);
return v_r_14_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVBit_decEq(lean_object* v_x_17_, lean_object* v_x_18_){
_start:
{
lean_object* v_var_19_; lean_object* v_w_20_; lean_object* v_idx_21_; lean_object* v_var_22_; lean_object* v_w_23_; lean_object* v_idx_24_; uint8_t v___x_25_; 
v_var_19_ = lean_ctor_get(v_x_17_, 0);
v_w_20_ = lean_ctor_get(v_x_17_, 1);
v_idx_21_ = lean_ctor_get(v_x_17_, 2);
v_var_22_ = lean_ctor_get(v_x_18_, 0);
v_w_23_ = lean_ctor_get(v_x_18_, 1);
v_idx_24_ = lean_ctor_get(v_x_18_, 2);
v___x_25_ = lean_nat_dec_eq(v_var_19_, v_var_22_);
if (v___x_25_ == 0)
{
return v___x_25_;
}
else
{
uint8_t v___x_26_; 
v___x_26_ = lean_nat_dec_eq(v_w_20_, v_w_23_);
if (v___x_26_ == 0)
{
return v___x_26_;
}
else
{
uint8_t v___x_27_; 
v___x_27_ = lean_nat_dec_eq(v_idx_21_, v_idx_24_);
return v___x_27_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVBit_decEq___boxed(lean_object* v_x_28_, lean_object* v_x_29_){
_start:
{
uint8_t v_res_30_; lean_object* v_r_31_; 
v_res_30_ = l_Std_Tactic_BVDecide_instDecidableEqBVBit_decEq(v_x_28_, v_x_29_);
lean_dec_ref(v_x_29_);
lean_dec_ref(v_x_28_);
v_r_31_ = lean_box(v_res_30_);
return v_r_31_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVBit(lean_object* v_x_32_, lean_object* v_x_33_){
_start:
{
uint8_t v___x_34_; 
v___x_34_ = l_Std_Tactic_BVDecide_instDecidableEqBVBit_decEq(v_x_32_, v_x_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVBit___boxed(lean_object* v_x_35_, lean_object* v_x_36_){
_start:
{
uint8_t v_res_37_; lean_object* v_r_38_; 
v_res_37_ = l_Std_Tactic_BVDecide_instDecidableEqBVBit(v_x_35_, v_x_36_);
lean_dec_ref(v_x_36_);
lean_dec_ref(v_x_35_);
v_r_38_ = lean_box(v_res_37_);
return v_r_38_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Tactic_BVDecide_instReprBVBit_repr_spec__0(lean_object* v_a_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = lean_nat_to_int(v_a_39_);
return v___x_40_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = lean_unsigned_to_nat(7u);
v___x_55_ = lean_nat_to_int(v___x_54_);
return v___x_55_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_62_; lean_object* v___x_63_; 
v___x_62_ = lean_unsigned_to_nat(5u);
v___x_63_ = lean_nat_to_int(v___x_62_);
return v___x_63_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__16(void){
_start:
{
lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_68_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__0));
v___x_69_ = lean_string_length(v___x_68_);
return v___x_69_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__17(void){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_70_ = lean_obj_once(&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__16, &l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__16_once, _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__16);
v___x_71_ = lean_nat_to_int(v___x_70_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg(lean_object* v_x_76_){
_start:
{
lean_object* v_var_77_; lean_object* v_w_78_; lean_object* v_idx_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; uint8_t v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; 
v_var_77_ = lean_ctor_get(v_x_76_, 0);
v_w_78_ = lean_ctor_get(v_x_76_, 1);
v_idx_79_ = lean_ctor_get(v_x_76_, 2);
v___x_80_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__5));
v___x_81_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__6));
v___x_82_ = lean_obj_once(&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__7, &l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__7_once, _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__7);
v___x_83_ = l_Nat_reprFast(v_var_77_);
v___x_84_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_84_, 0, v___x_83_);
v___x_85_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_85_, 0, v___x_82_);
lean_ctor_set(v___x_85_, 1, v___x_84_);
v___x_86_ = 0;
v___x_87_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_87_, 0, v___x_85_);
lean_ctor_set_uint8(v___x_87_, sizeof(void*)*1, v___x_86_);
v___x_88_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_88_, 0, v___x_81_);
lean_ctor_set(v___x_88_, 1, v___x_87_);
v___x_89_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__9));
v___x_90_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_90_, 0, v___x_88_);
lean_ctor_set(v___x_90_, 1, v___x_89_);
v___x_91_ = lean_box(1);
v___x_92_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_92_, 0, v___x_90_);
lean_ctor_set(v___x_92_, 1, v___x_91_);
v___x_93_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__11));
v___x_94_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_94_, 0, v___x_92_);
lean_ctor_set(v___x_94_, 1, v___x_93_);
v___x_95_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_95_, 0, v___x_94_);
lean_ctor_set(v___x_95_, 1, v___x_80_);
v___x_96_ = lean_obj_once(&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__12, &l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__12_once, _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__12);
v___x_97_ = l_Nat_reprFast(v_w_78_);
v___x_98_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_98_, 0, v___x_97_);
v___x_99_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_96_);
lean_ctor_set(v___x_99_, 1, v___x_98_);
v___x_100_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_100_, 0, v___x_99_);
lean_ctor_set_uint8(v___x_100_, sizeof(void*)*1, v___x_86_);
v___x_101_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_101_, 0, v___x_95_);
lean_ctor_set(v___x_101_, 1, v___x_100_);
v___x_102_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_102_, 0, v___x_101_);
lean_ctor_set(v___x_102_, 1, v___x_89_);
v___x_103_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_103_, 0, v___x_102_);
lean_ctor_set(v___x_103_, 1, v___x_91_);
v___x_104_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__14));
v___x_105_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_105_, 0, v___x_103_);
lean_ctor_set(v___x_105_, 1, v___x_104_);
v___x_106_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_106_, 0, v___x_105_);
lean_ctor_set(v___x_106_, 1, v___x_80_);
v___x_107_ = l_Nat_reprFast(v_idx_79_);
v___x_108_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_108_, 0, v___x_107_);
v___x_109_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_109_, 0, v___x_82_);
lean_ctor_set(v___x_109_, 1, v___x_108_);
v___x_110_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_110_, 0, v___x_109_);
lean_ctor_set_uint8(v___x_110_, sizeof(void*)*1, v___x_86_);
v___x_111_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_111_, 0, v___x_106_);
lean_ctor_set(v___x_111_, 1, v___x_110_);
v___x_112_ = lean_obj_once(&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__17, &l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__17_once, _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__17);
v___x_113_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__18));
v___x_114_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_114_, 0, v___x_113_);
lean_ctor_set(v___x_114_, 1, v___x_111_);
v___x_115_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__19));
v___x_116_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_116_, 0, v___x_114_);
lean_ctor_set(v___x_116_, 1, v___x_115_);
v___x_117_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_117_, 0, v___x_112_);
lean_ctor_set(v___x_117_, 1, v___x_116_);
v___x_118_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_118_, 0, v___x_117_);
lean_ctor_set_uint8(v___x_118_, sizeof(void*)*1, v___x_86_);
return v___x_118_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___boxed(lean_object* v_x_119_){
_start:
{
lean_object* v_res_120_; 
v_res_120_ = l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg(v_x_119_);
lean_dec_ref(v_x_119_);
return v_res_120_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr(lean_object* v_x_121_, lean_object* v_prec_122_){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg(v_x_121_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___boxed(lean_object* v_x_124_, lean_object* v_prec_125_){
_start:
{
lean_object* v_res_126_; 
v_res_126_ = l_Std_Tactic_BVDecide_instReprBVBit_repr(v_x_124_, v_prec_125_);
lean_dec(v_prec_125_);
lean_dec_ref(v_x_124_);
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instToStringBVBit___lam__0(lean_object* v_b_132_){
_start:
{
lean_object* v_var_133_; lean_object* v_idx_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; 
v_var_133_ = lean_ctor_get(v_b_132_, 0);
v_idx_134_ = lean_ctor_get(v_b_132_, 2);
v___x_135_ = ((lean_object*)(l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__0));
v___x_136_ = l_Nat_reprFast(v_var_133_);
v___x_137_ = lean_string_append(v___x_135_, v___x_136_);
lean_dec_ref(v___x_136_);
v___x_138_ = ((lean_object*)(l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__1));
v___x_139_ = lean_string_append(v___x_137_, v___x_138_);
v___x_140_ = l_Nat_reprFast(v_idx_134_);
v___x_141_ = lean_string_append(v___x_139_, v___x_140_);
lean_dec_ref(v___x_140_);
v___x_142_ = ((lean_object*)(l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__2));
v___x_143_ = lean_string_append(v___x_141_, v___x_142_);
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___boxed(lean_object* v_b_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = l_Std_Tactic_BVDecide_instToStringBVBit___lam__0(v_b_144_);
lean_dec_ref(v_b_144_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorIdx___impl(uint8_t v_x_152_){
_start:
{
lean_object* v___x_153_; lean_object* v___x_154_; 
v___x_153_ = lean_box(v_x_152_);
v___x_154_ = lean_obj_tag_nat(v___x_153_);
lean_dec(v___x_153_);
return v___x_154_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorIdx___impl___boxed(lean_object* v_x_155_){
_start:
{
uint8_t v_x_4__boxed_156_; lean_object* v_res_157_; 
v_x_4__boxed_156_ = lean_unbox(v_x_155_);
v_res_157_ = l_Std_Tactic_BVDecide_BVBinOp_ctorIdx___impl(v_x_4__boxed_156_);
return v_res_157_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorElim___redArg(lean_object* v_k_158_){
_start:
{
lean_inc(v_k_158_);
return v_k_158_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorElim___redArg___boxed(lean_object* v_k_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = l_Std_Tactic_BVDecide_BVBinOp_ctorElim___redArg(v_k_159_);
lean_dec(v_k_159_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorElim(lean_object* v_motive_161_, lean_object* v_ctorIdx_162_, uint8_t v_t_163_, lean_object* v_h_164_, lean_object* v_k_165_){
_start:
{
lean_inc(v_k_165_);
return v_k_165_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorElim___boxed(lean_object* v_motive_166_, lean_object* v_ctorIdx_167_, lean_object* v_t_168_, lean_object* v_h_169_, lean_object* v_k_170_){
_start:
{
uint8_t v_t_boxed_171_; lean_object* v_res_172_; 
v_t_boxed_171_ = lean_unbox(v_t_168_);
v_res_172_ = l_Std_Tactic_BVDecide_BVBinOp_ctorElim(v_motive_166_, v_ctorIdx_167_, v_t_boxed_171_, v_h_169_, v_k_170_);
lean_dec(v_k_170_);
lean_dec(v_ctorIdx_167_);
return v_res_172_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_and_elim___redArg(lean_object* v_and_173_){
_start:
{
lean_inc(v_and_173_);
return v_and_173_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_and_elim___redArg___boxed(lean_object* v_and_174_){
_start:
{
lean_object* v_res_175_; 
v_res_175_ = l_Std_Tactic_BVDecide_BVBinOp_and_elim___redArg(v_and_174_);
lean_dec(v_and_174_);
return v_res_175_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_and_elim(lean_object* v_motive_176_, uint8_t v_t_177_, lean_object* v_h_178_, lean_object* v_and_179_){
_start:
{
lean_inc(v_and_179_);
return v_and_179_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_and_elim___boxed(lean_object* v_motive_180_, lean_object* v_t_181_, lean_object* v_h_182_, lean_object* v_and_183_){
_start:
{
uint8_t v_t_boxed_184_; lean_object* v_res_185_; 
v_t_boxed_184_ = lean_unbox(v_t_181_);
v_res_185_ = l_Std_Tactic_BVDecide_BVBinOp_and_elim(v_motive_180_, v_t_boxed_184_, v_h_182_, v_and_183_);
lean_dec(v_and_183_);
return v_res_185_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_or_elim___redArg(lean_object* v_or_186_){
_start:
{
lean_inc(v_or_186_);
return v_or_186_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_or_elim___redArg___boxed(lean_object* v_or_187_){
_start:
{
lean_object* v_res_188_; 
v_res_188_ = l_Std_Tactic_BVDecide_BVBinOp_or_elim___redArg(v_or_187_);
lean_dec(v_or_187_);
return v_res_188_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_or_elim(lean_object* v_motive_189_, uint8_t v_t_190_, lean_object* v_h_191_, lean_object* v_or_192_){
_start:
{
lean_inc(v_or_192_);
return v_or_192_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_or_elim___boxed(lean_object* v_motive_193_, lean_object* v_t_194_, lean_object* v_h_195_, lean_object* v_or_196_){
_start:
{
uint8_t v_t_boxed_197_; lean_object* v_res_198_; 
v_t_boxed_197_ = lean_unbox(v_t_194_);
v_res_198_ = l_Std_Tactic_BVDecide_BVBinOp_or_elim(v_motive_193_, v_t_boxed_197_, v_h_195_, v_or_196_);
lean_dec(v_or_196_);
return v_res_198_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_xor_elim___redArg(lean_object* v_xor_199_){
_start:
{
lean_inc(v_xor_199_);
return v_xor_199_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_xor_elim___redArg___boxed(lean_object* v_xor_200_){
_start:
{
lean_object* v_res_201_; 
v_res_201_ = l_Std_Tactic_BVDecide_BVBinOp_xor_elim___redArg(v_xor_200_);
lean_dec(v_xor_200_);
return v_res_201_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_xor_elim(lean_object* v_motive_202_, uint8_t v_t_203_, lean_object* v_h_204_, lean_object* v_xor_205_){
_start:
{
lean_inc(v_xor_205_);
return v_xor_205_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_xor_elim___boxed(lean_object* v_motive_206_, lean_object* v_t_207_, lean_object* v_h_208_, lean_object* v_xor_209_){
_start:
{
uint8_t v_t_boxed_210_; lean_object* v_res_211_; 
v_t_boxed_210_ = lean_unbox(v_t_207_);
v_res_211_ = l_Std_Tactic_BVDecide_BVBinOp_xor_elim(v_motive_206_, v_t_boxed_210_, v_h_208_, v_xor_209_);
lean_dec(v_xor_209_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_add_elim___redArg(lean_object* v_add_212_){
_start:
{
lean_inc(v_add_212_);
return v_add_212_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_add_elim___redArg___boxed(lean_object* v_add_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = l_Std_Tactic_BVDecide_BVBinOp_add_elim___redArg(v_add_213_);
lean_dec(v_add_213_);
return v_res_214_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_add_elim(lean_object* v_motive_215_, uint8_t v_t_216_, lean_object* v_h_217_, lean_object* v_add_218_){
_start:
{
lean_inc(v_add_218_);
return v_add_218_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_add_elim___boxed(lean_object* v_motive_219_, lean_object* v_t_220_, lean_object* v_h_221_, lean_object* v_add_222_){
_start:
{
uint8_t v_t_boxed_223_; lean_object* v_res_224_; 
v_t_boxed_223_ = lean_unbox(v_t_220_);
v_res_224_ = l_Std_Tactic_BVDecide_BVBinOp_add_elim(v_motive_219_, v_t_boxed_223_, v_h_221_, v_add_222_);
lean_dec(v_add_222_);
return v_res_224_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_mul_elim___redArg(lean_object* v_mul_225_){
_start:
{
lean_inc(v_mul_225_);
return v_mul_225_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_mul_elim___redArg___boxed(lean_object* v_mul_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l_Std_Tactic_BVDecide_BVBinOp_mul_elim___redArg(v_mul_226_);
lean_dec(v_mul_226_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_mul_elim(lean_object* v_motive_228_, uint8_t v_t_229_, lean_object* v_h_230_, lean_object* v_mul_231_){
_start:
{
lean_inc(v_mul_231_);
return v_mul_231_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_mul_elim___boxed(lean_object* v_motive_232_, lean_object* v_t_233_, lean_object* v_h_234_, lean_object* v_mul_235_){
_start:
{
uint8_t v_t_boxed_236_; lean_object* v_res_237_; 
v_t_boxed_236_ = lean_unbox(v_t_233_);
v_res_237_ = l_Std_Tactic_BVDecide_BVBinOp_mul_elim(v_motive_232_, v_t_boxed_236_, v_h_234_, v_mul_235_);
lean_dec(v_mul_235_);
return v_res_237_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_udiv_elim___redArg(lean_object* v_udiv_238_){
_start:
{
lean_inc(v_udiv_238_);
return v_udiv_238_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_udiv_elim___redArg___boxed(lean_object* v_udiv_239_){
_start:
{
lean_object* v_res_240_; 
v_res_240_ = l_Std_Tactic_BVDecide_BVBinOp_udiv_elim___redArg(v_udiv_239_);
lean_dec(v_udiv_239_);
return v_res_240_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_udiv_elim(lean_object* v_motive_241_, uint8_t v_t_242_, lean_object* v_h_243_, lean_object* v_udiv_244_){
_start:
{
lean_inc(v_udiv_244_);
return v_udiv_244_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_udiv_elim___boxed(lean_object* v_motive_245_, lean_object* v_t_246_, lean_object* v_h_247_, lean_object* v_udiv_248_){
_start:
{
uint8_t v_t_boxed_249_; lean_object* v_res_250_; 
v_t_boxed_249_ = lean_unbox(v_t_246_);
v_res_250_ = l_Std_Tactic_BVDecide_BVBinOp_udiv_elim(v_motive_245_, v_t_boxed_249_, v_h_247_, v_udiv_248_);
lean_dec(v_udiv_248_);
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_umod_elim___redArg(lean_object* v_umod_251_){
_start:
{
lean_inc(v_umod_251_);
return v_umod_251_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_umod_elim___redArg___boxed(lean_object* v_umod_252_){
_start:
{
lean_object* v_res_253_; 
v_res_253_ = l_Std_Tactic_BVDecide_BVBinOp_umod_elim___redArg(v_umod_252_);
lean_dec(v_umod_252_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_umod_elim(lean_object* v_motive_254_, uint8_t v_t_255_, lean_object* v_h_256_, lean_object* v_umod_257_){
_start:
{
lean_inc(v_umod_257_);
return v_umod_257_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_umod_elim___boxed(lean_object* v_motive_258_, lean_object* v_t_259_, lean_object* v_h_260_, lean_object* v_umod_261_){
_start:
{
uint8_t v_t_boxed_262_; lean_object* v_res_263_; 
v_t_boxed_262_ = lean_unbox(v_t_259_);
v_res_263_ = l_Std_Tactic_BVDecide_BVBinOp_umod_elim(v_motive_258_, v_t_boxed_262_, v_h_260_, v_umod_261_);
lean_dec(v_umod_261_);
return v_res_263_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVBinOp_hash(uint8_t v_x_264_){
_start:
{
switch(v_x_264_)
{
case 0:
{
uint64_t v___x_265_; 
v___x_265_ = 0ULL;
return v___x_265_;
}
case 1:
{
uint64_t v___x_266_; 
v___x_266_ = 1ULL;
return v___x_266_;
}
case 2:
{
uint64_t v___x_267_; 
v___x_267_ = 2ULL;
return v___x_267_;
}
case 3:
{
uint64_t v___x_268_; 
v___x_268_ = 3ULL;
return v___x_268_;
}
case 4:
{
uint64_t v___x_269_; 
v___x_269_ = 4ULL;
return v___x_269_;
}
case 5:
{
uint64_t v___x_270_; 
v___x_270_ = 5ULL;
return v___x_270_;
}
default: 
{
uint64_t v___x_271_; 
v___x_271_ = 6ULL;
return v___x_271_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVBinOp_hash___boxed(lean_object* v_x_272_){
_start:
{
uint8_t v_x_88__boxed_273_; uint64_t v_res_274_; lean_object* v_r_275_; 
v_x_88__boxed_273_ = lean_unbox(v_x_272_);
v_res_274_ = l_Std_Tactic_BVDecide_instHashableBVBinOp_hash(v_x_88__boxed_273_);
v_r_275_ = lean_box_uint64(v_res_274_);
return v_r_275_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVBinOp_ofNat(lean_object* v_n_278_){
_start:
{
lean_object* v___x_279_; uint8_t v___x_280_; 
v___x_279_ = lean_unsigned_to_nat(2u);
v___x_280_ = lean_nat_dec_le(v_n_278_, v___x_279_);
if (v___x_280_ == 0)
{
lean_object* v___x_281_; uint8_t v___x_282_; 
v___x_281_ = lean_unsigned_to_nat(4u);
v___x_282_ = lean_nat_dec_le(v_n_278_, v___x_281_);
if (v___x_282_ == 0)
{
lean_object* v___x_283_; uint8_t v___x_284_; 
v___x_283_ = lean_unsigned_to_nat(5u);
v___x_284_ = lean_nat_dec_le(v_n_278_, v___x_283_);
if (v___x_284_ == 0)
{
uint8_t v___x_285_; 
v___x_285_ = 6;
return v___x_285_;
}
else
{
uint8_t v___x_286_; 
v___x_286_ = 5;
return v___x_286_;
}
}
else
{
lean_object* v___x_287_; uint8_t v___x_288_; 
v___x_287_ = lean_unsigned_to_nat(3u);
v___x_288_ = lean_nat_dec_le(v_n_278_, v___x_287_);
if (v___x_288_ == 0)
{
uint8_t v___x_289_; 
v___x_289_ = 4;
return v___x_289_;
}
else
{
uint8_t v___x_290_; 
v___x_290_ = 3;
return v___x_290_;
}
}
}
else
{
lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_291_ = lean_unsigned_to_nat(0u);
v___x_292_ = lean_nat_dec_le(v_n_278_, v___x_291_);
if (v___x_292_ == 0)
{
lean_object* v___x_293_; uint8_t v___x_294_; 
v___x_293_ = lean_unsigned_to_nat(1u);
v___x_294_ = lean_nat_dec_le(v_n_278_, v___x_293_);
if (v___x_294_ == 0)
{
uint8_t v___x_295_; 
v___x_295_ = 2;
return v___x_295_;
}
else
{
uint8_t v___x_296_; 
v___x_296_ = 1;
return v___x_296_;
}
}
else
{
uint8_t v___x_297_; 
v___x_297_ = 0;
return v___x_297_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ofNat___boxed(lean_object* v_n_298_){
_start:
{
uint8_t v_res_299_; lean_object* v_r_300_; 
v_res_299_ = l_Std_Tactic_BVDecide_BVBinOp_ofNat(v_n_298_);
lean_dec(v_n_298_);
v_r_300_ = lean_box(v_res_299_);
return v_r_300_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVBinOp(uint8_t v_x_301_, uint8_t v_y_302_){
_start:
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; uint8_t v___x_307_; 
v___x_303_ = lean_box(v_x_301_);
v___x_304_ = lean_obj_tag_nat(v___x_303_);
lean_dec(v___x_303_);
v___x_305_ = lean_box(v_y_302_);
v___x_306_ = lean_obj_tag_nat(v___x_305_);
lean_dec(v___x_305_);
v___x_307_ = lean_nat_dec_eq(v___x_304_, v___x_306_);
return v___x_307_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVBinOp___boxed(lean_object* v_x_308_, lean_object* v_y_309_){
_start:
{
uint8_t v_x_23__boxed_310_; uint8_t v_y_24__boxed_311_; uint8_t v_res_312_; lean_object* v_r_313_; 
v_x_23__boxed_310_ = lean_unbox(v_x_308_);
v_y_24__boxed_311_ = lean_unbox(v_y_309_);
v_res_312_ = l_Std_Tactic_BVDecide_instDecidableEqBVBinOp(v_x_23__boxed_310_, v_y_24__boxed_311_);
v_r_313_ = lean_box(v_res_312_);
return v_r_313_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_toString(uint8_t v_x_321_){
_start:
{
switch(v_x_321_)
{
case 0:
{
lean_object* v___x_322_; 
v___x_322_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__0));
return v___x_322_;
}
case 1:
{
lean_object* v___x_323_; 
v___x_323_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__1));
return v___x_323_;
}
case 2:
{
lean_object* v___x_324_; 
v___x_324_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__2));
return v___x_324_;
}
case 3:
{
lean_object* v___x_325_; 
v___x_325_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__3));
return v___x_325_;
}
case 4:
{
lean_object* v___x_326_; 
v___x_326_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__4));
return v___x_326_;
}
case 5:
{
lean_object* v___x_327_; 
v___x_327_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__5));
return v___x_327_;
}
default: 
{
lean_object* v___x_328_; 
v___x_328_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__6));
return v___x_328_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_toString___boxed(lean_object* v_x_329_){
_start:
{
uint8_t v_x_67__boxed_330_; lean_object* v_res_331_; 
v_x_67__boxed_330_ = lean_unbox(v_x_329_);
v_res_331_ = l_Std_Tactic_BVDecide_BVBinOp_toString(v_x_67__boxed_330_);
return v_res_331_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_eval(lean_object* v_w_334_, uint8_t v_x_335_, lean_object* v_a_336_, lean_object* v_a_337_){
_start:
{
switch(v_x_335_)
{
case 0:
{
lean_object* v___x_338_; 
v___x_338_ = lean_nat_land(v_a_336_, v_a_337_);
return v___x_338_;
}
case 1:
{
lean_object* v___x_339_; 
v___x_339_ = lean_nat_lor(v_a_336_, v_a_337_);
return v___x_339_;
}
case 2:
{
lean_object* v___x_340_; 
v___x_340_ = lean_nat_lxor(v_a_336_, v_a_337_);
return v___x_340_;
}
case 3:
{
lean_object* v___x_341_; 
v___x_341_ = l_BitVec_add(v_w_334_, v_a_336_, v_a_337_);
return v___x_341_;
}
case 4:
{
lean_object* v___x_342_; 
v___x_342_ = l_BitVec_mul(v_w_334_, v_a_336_, v_a_337_);
return v___x_342_;
}
case 5:
{
lean_object* v___x_343_; 
v___x_343_ = lean_nat_div(v_a_336_, v_a_337_);
return v___x_343_;
}
default: 
{
lean_object* v___x_344_; 
v___x_344_ = lean_nat_mod(v_a_336_, v_a_337_);
return v___x_344_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_eval___boxed(lean_object* v_w_345_, lean_object* v_x_346_, lean_object* v_a_347_, lean_object* v_a_348_){
_start:
{
uint8_t v_x_259__boxed_349_; lean_object* v_res_350_; 
v_x_259__boxed_349_ = lean_unbox(v_x_346_);
v_res_350_ = l_Std_Tactic_BVDecide_BVBinOp_eval(v_w_345_, v_x_259__boxed_349_, v_a_347_, v_a_348_);
lean_dec(v_a_348_);
lean_dec(v_a_347_);
lean_dec(v_w_345_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorIdx___impl(lean_object* v_x_351_){
_start:
{
lean_object* v___x_352_; 
v___x_352_ = lean_obj_tag_nat(v_x_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorIdx___impl___boxed(lean_object* v_x_353_){
_start:
{
lean_object* v_res_354_; 
v_res_354_ = l_Std_Tactic_BVDecide_BVUnOp_ctorIdx___impl(v_x_353_);
lean_dec(v_x_353_);
return v_res_354_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(lean_object* v_t_355_, lean_object* v_k_356_){
_start:
{
switch(lean_obj_tag(v_t_355_))
{
case 1:
{
lean_object* v_n_357_; lean_object* v___x_358_; 
v_n_357_ = lean_ctor_get(v_t_355_, 0);
lean_inc(v_n_357_);
lean_dec_ref_known(v_t_355_, 1);
v___x_358_ = lean_apply_1(v_k_356_, v_n_357_);
return v___x_358_;
}
case 2:
{
lean_object* v_n_359_; lean_object* v___x_360_; 
v_n_359_ = lean_ctor_get(v_t_355_, 0);
lean_inc(v_n_359_);
lean_dec_ref_known(v_t_355_, 1);
v___x_360_ = lean_apply_1(v_k_356_, v_n_359_);
return v___x_360_;
}
case 3:
{
lean_object* v_n_361_; lean_object* v___x_362_; 
v_n_361_ = lean_ctor_get(v_t_355_, 0);
lean_inc(v_n_361_);
lean_dec_ref_known(v_t_355_, 1);
v___x_362_ = lean_apply_1(v_k_356_, v_n_361_);
return v___x_362_;
}
default: 
{
lean_dec(v_t_355_);
return v_k_356_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorElim(lean_object* v_motive_363_, lean_object* v_ctorIdx_364_, lean_object* v_t_365_, lean_object* v_h_366_, lean_object* v_k_367_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_365_, v_k_367_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorElim___boxed(lean_object* v_motive_369_, lean_object* v_ctorIdx_370_, lean_object* v_t_371_, lean_object* v_h_372_, lean_object* v_k_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim(v_motive_369_, v_ctorIdx_370_, v_t_371_, v_h_372_, v_k_373_);
lean_dec(v_ctorIdx_370_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_not_elim___redArg(lean_object* v_t_375_, lean_object* v_not_376_){
_start:
{
lean_object* v___x_377_; 
v___x_377_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_375_, v_not_376_);
return v___x_377_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_not_elim(lean_object* v_motive_378_, lean_object* v_t_379_, lean_object* v_h_380_, lean_object* v_not_381_){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_379_, v_not_381_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_rotateLeft_elim___redArg(lean_object* v_t_383_, lean_object* v_rotateLeft_384_){
_start:
{
lean_object* v___x_385_; 
v___x_385_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_383_, v_rotateLeft_384_);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_rotateLeft_elim(lean_object* v_motive_386_, lean_object* v_t_387_, lean_object* v_h_388_, lean_object* v_rotateLeft_389_){
_start:
{
lean_object* v___x_390_; 
v___x_390_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_387_, v_rotateLeft_389_);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_rotateRight_elim___redArg(lean_object* v_t_391_, lean_object* v_rotateRight_392_){
_start:
{
lean_object* v___x_393_; 
v___x_393_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_391_, v_rotateRight_392_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_rotateRight_elim(lean_object* v_motive_394_, lean_object* v_t_395_, lean_object* v_h_396_, lean_object* v_rotateRight_397_){
_start:
{
lean_object* v___x_398_; 
v___x_398_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_395_, v_rotateRight_397_);
return v___x_398_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_arithShiftRightConst_elim___redArg(lean_object* v_t_399_, lean_object* v_arithShiftRightConst_400_){
_start:
{
lean_object* v___x_401_; 
v___x_401_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_399_, v_arithShiftRightConst_400_);
return v___x_401_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_arithShiftRightConst_elim(lean_object* v_motive_402_, lean_object* v_t_403_, lean_object* v_h_404_, lean_object* v_arithShiftRightConst_405_){
_start:
{
lean_object* v___x_406_; 
v___x_406_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_403_, v_arithShiftRightConst_405_);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_reverse_elim___redArg(lean_object* v_t_407_, lean_object* v_reverse_408_){
_start:
{
lean_object* v___x_409_; 
v___x_409_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_407_, v_reverse_408_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_reverse_elim(lean_object* v_motive_410_, lean_object* v_t_411_, lean_object* v_h_412_, lean_object* v_reverse_413_){
_start:
{
lean_object* v___x_414_; 
v___x_414_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_411_, v_reverse_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_clz_elim___redArg(lean_object* v_t_415_, lean_object* v_clz_416_){
_start:
{
lean_object* v___x_417_; 
v___x_417_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_415_, v_clz_416_);
return v___x_417_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_clz_elim(lean_object* v_motive_418_, lean_object* v_t_419_, lean_object* v_h_420_, lean_object* v_clz_421_){
_start:
{
lean_object* v___x_422_; 
v___x_422_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_419_, v_clz_421_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_cpop_elim___redArg(lean_object* v_t_423_, lean_object* v_cpop_424_){
_start:
{
lean_object* v___x_425_; 
v___x_425_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_423_, v_cpop_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_cpop_elim(lean_object* v_motive_426_, lean_object* v_t_427_, lean_object* v_h_428_, lean_object* v_cpop_429_){
_start:
{
lean_object* v___x_430_; 
v___x_430_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_427_, v_cpop_429_);
return v___x_430_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVUnOp_hash(lean_object* v_x_431_){
_start:
{
switch(lean_obj_tag(v_x_431_))
{
case 0:
{
uint64_t v___x_432_; 
v___x_432_ = 0ULL;
return v___x_432_;
}
case 1:
{
lean_object* v_n_433_; uint64_t v___x_434_; uint64_t v___x_435_; uint64_t v___x_436_; 
v_n_433_ = lean_ctor_get(v_x_431_, 0);
v___x_434_ = 1ULL;
v___x_435_ = lean_uint64_of_nat(v_n_433_);
v___x_436_ = lean_uint64_mix_hash(v___x_434_, v___x_435_);
return v___x_436_;
}
case 2:
{
lean_object* v_n_437_; uint64_t v___x_438_; uint64_t v___x_439_; uint64_t v___x_440_; 
v_n_437_ = lean_ctor_get(v_x_431_, 0);
v___x_438_ = 2ULL;
v___x_439_ = lean_uint64_of_nat(v_n_437_);
v___x_440_ = lean_uint64_mix_hash(v___x_438_, v___x_439_);
return v___x_440_;
}
case 3:
{
lean_object* v_n_441_; uint64_t v___x_442_; uint64_t v___x_443_; uint64_t v___x_444_; 
v_n_441_ = lean_ctor_get(v_x_431_, 0);
v___x_442_ = 3ULL;
v___x_443_ = lean_uint64_of_nat(v_n_441_);
v___x_444_ = lean_uint64_mix_hash(v___x_442_, v___x_443_);
return v___x_444_;
}
case 4:
{
uint64_t v___x_445_; 
v___x_445_ = 4ULL;
return v___x_445_;
}
case 5:
{
uint64_t v___x_446_; 
v___x_446_ = 5ULL;
return v___x_446_;
}
default: 
{
uint64_t v___x_447_; 
v___x_447_ = 6ULL;
return v___x_447_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVUnOp_hash___boxed(lean_object* v_x_448_){
_start:
{
uint64_t v_res_449_; lean_object* v_r_450_; 
v_res_449_ = l_Std_Tactic_BVDecide_instHashableBVUnOp_hash(v_x_448_);
lean_dec(v_x_448_);
v_r_450_ = lean_box_uint64(v_res_449_);
return v_r_450_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVUnOp_decEq(lean_object* v_x_453_, lean_object* v_x_454_){
_start:
{
switch(lean_obj_tag(v_x_453_))
{
case 0:
{
if (lean_obj_tag(v_x_454_) == 0)
{
uint8_t v___x_455_; 
v___x_455_ = 1;
return v___x_455_;
}
else
{
uint8_t v___x_456_; 
v___x_456_ = 0;
return v___x_456_;
}
}
case 1:
{
if (lean_obj_tag(v_x_454_) == 1)
{
lean_object* v_n_457_; lean_object* v_n_458_; uint8_t v___x_459_; 
v_n_457_ = lean_ctor_get(v_x_453_, 0);
v_n_458_ = lean_ctor_get(v_x_454_, 0);
v___x_459_ = lean_nat_dec_eq(v_n_457_, v_n_458_);
return v___x_459_;
}
else
{
uint8_t v___x_460_; 
v___x_460_ = 0;
return v___x_460_;
}
}
case 2:
{
if (lean_obj_tag(v_x_454_) == 2)
{
lean_object* v_n_461_; lean_object* v_n_462_; uint8_t v___x_463_; 
v_n_461_ = lean_ctor_get(v_x_453_, 0);
v_n_462_ = lean_ctor_get(v_x_454_, 0);
v___x_463_ = lean_nat_dec_eq(v_n_461_, v_n_462_);
return v___x_463_;
}
else
{
uint8_t v___x_464_; 
v___x_464_ = 0;
return v___x_464_;
}
}
case 3:
{
if (lean_obj_tag(v_x_454_) == 3)
{
lean_object* v_n_465_; lean_object* v_n_466_; uint8_t v___x_467_; 
v_n_465_ = lean_ctor_get(v_x_453_, 0);
v_n_466_ = lean_ctor_get(v_x_454_, 0);
v___x_467_ = lean_nat_dec_eq(v_n_465_, v_n_466_);
return v___x_467_;
}
else
{
uint8_t v___x_468_; 
v___x_468_ = 0;
return v___x_468_;
}
}
case 4:
{
if (lean_obj_tag(v_x_454_) == 4)
{
uint8_t v___x_469_; 
v___x_469_ = 1;
return v___x_469_;
}
else
{
uint8_t v___x_470_; 
v___x_470_ = 0;
return v___x_470_;
}
}
case 5:
{
if (lean_obj_tag(v_x_454_) == 5)
{
uint8_t v___x_471_; 
v___x_471_ = 1;
return v___x_471_;
}
else
{
uint8_t v___x_472_; 
v___x_472_ = 0;
return v___x_472_;
}
}
default: 
{
if (lean_obj_tag(v_x_454_) == 6)
{
uint8_t v___x_473_; 
v___x_473_ = 1;
return v___x_473_;
}
else
{
uint8_t v___x_474_; 
v___x_474_ = 0;
return v___x_474_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVUnOp_decEq___boxed(lean_object* v_x_475_, lean_object* v_x_476_){
_start:
{
uint8_t v_res_477_; lean_object* v_r_478_; 
v_res_477_ = l_Std_Tactic_BVDecide_instDecidableEqBVUnOp_decEq(v_x_475_, v_x_476_);
lean_dec(v_x_476_);
lean_dec(v_x_475_);
v_r_478_ = lean_box(v_res_477_);
return v_r_478_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVUnOp(lean_object* v_x_479_, lean_object* v_x_480_){
_start:
{
uint8_t v___x_481_; 
v___x_481_ = l_Std_Tactic_BVDecide_instDecidableEqBVUnOp_decEq(v_x_479_, v_x_480_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVUnOp___boxed(lean_object* v_x_482_, lean_object* v_x_483_){
_start:
{
uint8_t v_res_484_; lean_object* v_r_485_; 
v_res_484_ = l_Std_Tactic_BVDecide_instDecidableEqBVUnOp(v_x_482_, v_x_483_);
lean_dec(v_x_483_);
lean_dec(v_x_482_);
v_r_485_ = lean_box(v_res_484_);
return v_r_485_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_toString(lean_object* v_x_493_){
_start:
{
switch(lean_obj_tag(v_x_493_))
{
case 0:
{
lean_object* v___x_494_; 
v___x_494_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVUnOp_toString___closed__0));
return v___x_494_;
}
case 1:
{
lean_object* v_n_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; 
v_n_495_ = lean_ctor_get(v_x_493_, 0);
v___x_496_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVUnOp_toString___closed__1));
v___x_497_ = l_Nat_reprFast(v_n_495_);
v___x_498_ = lean_string_append(v___x_496_, v___x_497_);
lean_dec_ref(v___x_497_);
return v___x_498_;
}
case 2:
{
lean_object* v_n_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; 
v_n_499_ = lean_ctor_get(v_x_493_, 0);
v___x_500_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVUnOp_toString___closed__2));
v___x_501_ = l_Nat_reprFast(v_n_499_);
v___x_502_ = lean_string_append(v___x_500_, v___x_501_);
lean_dec_ref(v___x_501_);
return v___x_502_;
}
case 3:
{
lean_object* v_n_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; 
v_n_503_ = lean_ctor_get(v_x_493_, 0);
v___x_504_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVUnOp_toString___closed__3));
v___x_505_ = l_Nat_reprFast(v_n_503_);
v___x_506_ = lean_string_append(v___x_504_, v___x_505_);
lean_dec_ref(v___x_505_);
return v___x_506_;
}
case 4:
{
lean_object* v___x_507_; 
v___x_507_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVUnOp_toString___closed__4));
return v___x_507_;
}
case 5:
{
lean_object* v___x_508_; 
v___x_508_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVUnOp_toString___closed__5));
return v___x_508_;
}
default: 
{
lean_object* v___x_509_; 
v___x_509_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVUnOp_toString___closed__6));
return v___x_509_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_toString___boxed(lean_object* v_x_510_){
_start:
{
lean_object* v_res_511_; 
v_res_511_ = l_Std_Tactic_BVDecide_BVUnOp_toString(v_x_510_);
lean_dec(v_x_510_);
return v_res_511_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_eval(lean_object* v_w_514_, lean_object* v_x_515_, lean_object* v_a_516_){
_start:
{
switch(lean_obj_tag(v_x_515_))
{
case 0:
{
lean_object* v___x_517_; 
v___x_517_ = l_BitVec_not(v_w_514_, v_a_516_);
lean_dec(v_a_516_);
lean_dec(v_w_514_);
return v___x_517_;
}
case 1:
{
lean_object* v_n_518_; lean_object* v___x_519_; 
v_n_518_ = lean_ctor_get(v_x_515_, 0);
v___x_519_ = l_BitVec_rotateLeft(v_w_514_, v_a_516_, v_n_518_);
lean_dec(v_a_516_);
lean_dec(v_w_514_);
return v___x_519_;
}
case 2:
{
lean_object* v_n_520_; lean_object* v___x_521_; 
v_n_520_ = lean_ctor_get(v_x_515_, 0);
v___x_521_ = l_BitVec_rotateRight(v_w_514_, v_a_516_, v_n_520_);
lean_dec(v_a_516_);
lean_dec(v_w_514_);
return v___x_521_;
}
case 3:
{
lean_object* v_n_522_; lean_object* v___x_523_; 
v_n_522_ = lean_ctor_get(v_x_515_, 0);
v___x_523_ = l_BitVec_sshiftRight(v_w_514_, v_a_516_, v_n_522_);
lean_dec(v_w_514_);
return v___x_523_;
}
case 4:
{
lean_object* v___x_524_; 
v___x_524_ = l_BitVec_reverse(v_w_514_, v_a_516_);
lean_dec(v_a_516_);
lean_dec(v_w_514_);
return v___x_524_;
}
case 5:
{
lean_object* v___x_525_; 
v___x_525_ = l_BitVec_clzFast(v_w_514_, v_a_516_);
lean_dec(v_a_516_);
lean_dec(v_w_514_);
return v___x_525_;
}
default: 
{
lean_object* v___x_526_; 
v___x_526_ = l_BitVec_cpop(v_w_514_, v_a_516_);
lean_dec(v_a_516_);
return v___x_526_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_eval___boxed(lean_object* v_w_527_, lean_object* v_x_528_, lean_object* v_a_529_){
_start:
{
lean_object* v_res_530_; 
v_res_530_ = l_Std_Tactic_BVDecide_BVUnOp_eval(v_w_527_, v_x_528_, v_a_529_);
lean_dec(v_x_528_);
return v_res_530_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl___redArg(lean_object* v_x_531_){
_start:
{
lean_object* v___x_532_; 
v___x_532_ = lean_obj_tag_nat(v_x_531_);
return v___x_532_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl___redArg___boxed(lean_object* v_x_533_){
_start:
{
lean_object* v_res_534_; 
v_res_534_ = l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl___redArg(v_x_533_);
lean_dec_ref(v_x_533_);
return v_res_534_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl(lean_object* v_a_535_, lean_object* v_x_536_){
_start:
{
lean_object* v___x_537_; 
v___x_537_ = lean_obj_tag_nat(v_x_536_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl___boxed(lean_object* v_a_538_, lean_object* v_x_539_){
_start:
{
lean_object* v_res_540_; 
v_res_540_ = l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl(v_a_538_, v_x_539_);
lean_dec_ref(v_x_539_);
lean_dec(v_a_538_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(lean_object* v_t_541_, lean_object* v_k_542_){
_start:
{
switch(lean_obj_tag(v_t_541_))
{
case 0:
{
lean_object* v_w_543_; lean_object* v_idx_544_; lean_object* v___x_545_; 
v_w_543_ = lean_ctor_get(v_t_541_, 0);
lean_inc(v_w_543_);
v_idx_544_ = lean_ctor_get(v_t_541_, 1);
lean_inc(v_idx_544_);
lean_dec_ref_known(v_t_541_, 2);
v___x_545_ = lean_apply_2(v_k_542_, v_w_543_, v_idx_544_);
return v___x_545_;
}
case 1:
{
lean_object* v_w_546_; lean_object* v_val_547_; lean_object* v___x_548_; 
v_w_546_ = lean_ctor_get(v_t_541_, 0);
lean_inc(v_w_546_);
v_val_547_ = lean_ctor_get(v_t_541_, 1);
lean_inc(v_val_547_);
lean_dec_ref_known(v_t_541_, 2);
v___x_548_ = lean_apply_2(v_k_542_, v_w_546_, v_val_547_);
return v___x_548_;
}
case 2:
{
lean_object* v_w_549_; lean_object* v_start_550_; lean_object* v_len_551_; lean_object* v_expr_552_; lean_object* v___x_553_; 
v_w_549_ = lean_ctor_get(v_t_541_, 0);
lean_inc(v_w_549_);
v_start_550_ = lean_ctor_get(v_t_541_, 1);
lean_inc(v_start_550_);
v_len_551_ = lean_ctor_get(v_t_541_, 2);
lean_inc(v_len_551_);
v_expr_552_ = lean_ctor_get(v_t_541_, 3);
lean_inc_ref(v_expr_552_);
lean_dec_ref_known(v_t_541_, 4);
v___x_553_ = lean_apply_4(v_k_542_, v_w_549_, v_start_550_, v_len_551_, v_expr_552_);
return v___x_553_;
}
case 3:
{
lean_object* v_w_554_; lean_object* v_lhs_555_; uint8_t v_op_556_; lean_object* v_rhs_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v_w_554_ = lean_ctor_get(v_t_541_, 0);
lean_inc(v_w_554_);
v_lhs_555_ = lean_ctor_get(v_t_541_, 1);
lean_inc_ref(v_lhs_555_);
v_op_556_ = lean_ctor_get_uint8(v_t_541_, sizeof(void*)*3);
v_rhs_557_ = lean_ctor_get(v_t_541_, 2);
lean_inc_ref(v_rhs_557_);
lean_dec_ref_known(v_t_541_, 3);
v___x_558_ = lean_box(v_op_556_);
v___x_559_ = lean_apply_4(v_k_542_, v_w_554_, v_lhs_555_, v___x_558_, v_rhs_557_);
return v___x_559_;
}
case 4:
{
lean_object* v_w_560_; lean_object* v_op_561_; lean_object* v_operand_562_; lean_object* v___x_563_; 
v_w_560_ = lean_ctor_get(v_t_541_, 0);
lean_inc(v_w_560_);
v_op_561_ = lean_ctor_get(v_t_541_, 1);
lean_inc(v_op_561_);
v_operand_562_ = lean_ctor_get(v_t_541_, 2);
lean_inc_ref(v_operand_562_);
lean_dec_ref_known(v_t_541_, 3);
v___x_563_ = lean_apply_3(v_k_542_, v_w_560_, v_op_561_, v_operand_562_);
return v___x_563_;
}
case 5:
{
lean_object* v_l_564_; lean_object* v_r_565_; lean_object* v_w_566_; lean_object* v_lhs_567_; lean_object* v_rhs_568_; lean_object* v___x_569_; 
v_l_564_ = lean_ctor_get(v_t_541_, 0);
lean_inc(v_l_564_);
v_r_565_ = lean_ctor_get(v_t_541_, 1);
lean_inc(v_r_565_);
v_w_566_ = lean_ctor_get(v_t_541_, 2);
lean_inc(v_w_566_);
v_lhs_567_ = lean_ctor_get(v_t_541_, 3);
lean_inc_ref(v_lhs_567_);
v_rhs_568_ = lean_ctor_get(v_t_541_, 4);
lean_inc_ref(v_rhs_568_);
lean_dec_ref_known(v_t_541_, 5);
v___x_569_ = lean_apply_6(v_k_542_, v_l_564_, v_r_565_, v_w_566_, v_lhs_567_, v_rhs_568_, lean_box(0));
return v___x_569_;
}
case 6:
{
lean_object* v_w_570_; lean_object* v_w_x27_571_; lean_object* v_n_572_; lean_object* v_expr_573_; lean_object* v___x_574_; 
v_w_570_ = lean_ctor_get(v_t_541_, 0);
lean_inc(v_w_570_);
v_w_x27_571_ = lean_ctor_get(v_t_541_, 1);
lean_inc(v_w_x27_571_);
v_n_572_ = lean_ctor_get(v_t_541_, 2);
lean_inc(v_n_572_);
v_expr_573_ = lean_ctor_get(v_t_541_, 3);
lean_inc_ref(v_expr_573_);
lean_dec_ref_known(v_t_541_, 4);
v___x_574_ = lean_apply_5(v_k_542_, v_w_570_, v_w_x27_571_, v_n_572_, v_expr_573_, lean_box(0));
return v___x_574_;
}
default: 
{
lean_object* v_m_575_; lean_object* v_n_576_; lean_object* v_lhs_577_; lean_object* v_rhs_578_; lean_object* v___x_579_; 
v_m_575_ = lean_ctor_get(v_t_541_, 0);
lean_inc(v_m_575_);
v_n_576_ = lean_ctor_get(v_t_541_, 1);
lean_inc(v_n_576_);
v_lhs_577_ = lean_ctor_get(v_t_541_, 2);
lean_inc_ref(v_lhs_577_);
v_rhs_578_ = lean_ctor_get(v_t_541_, 3);
lean_inc_ref(v_rhs_578_);
lean_dec_ref(v_t_541_);
v___x_579_ = lean_apply_4(v_k_542_, v_m_575_, v_n_576_, v_lhs_577_, v_rhs_578_);
return v___x_579_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorElim(lean_object* v_motive_580_, lean_object* v_ctorIdx_581_, lean_object* v_a_582_, lean_object* v_t_583_, lean_object* v_h_584_, lean_object* v_k_585_){
_start:
{
lean_object* v___x_586_; 
v___x_586_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_583_, v_k_585_);
return v___x_586_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorElim___boxed(lean_object* v_motive_587_, lean_object* v_ctorIdx_588_, lean_object* v_a_589_, lean_object* v_t_590_, lean_object* v_h_591_, lean_object* v_k_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim(v_motive_587_, v_ctorIdx_588_, v_a_589_, v_t_590_, v_h_591_, v_k_592_);
lean_dec(v_a_589_);
lean_dec(v_ctorIdx_588_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_var_elim___redArg(lean_object* v_t_594_, lean_object* v_var_595_){
_start:
{
lean_object* v___x_596_; 
v___x_596_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_594_, v_var_595_);
return v___x_596_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_var_elim(lean_object* v_motive_597_, lean_object* v_a_598_, lean_object* v_t_599_, lean_object* v_h_600_, lean_object* v_var_601_){
_start:
{
lean_object* v___x_602_; 
v___x_602_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_599_, v_var_601_);
return v___x_602_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_var_elim___boxed(lean_object* v_motive_603_, lean_object* v_a_604_, lean_object* v_t_605_, lean_object* v_h_606_, lean_object* v_var_607_){
_start:
{
lean_object* v_res_608_; 
v_res_608_ = l_Std_Tactic_BVDecide_BVExpr_var_elim(v_motive_603_, v_a_604_, v_t_605_, v_h_606_, v_var_607_);
lean_dec(v_a_604_);
return v_res_608_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_const_elim___redArg(lean_object* v_t_609_, lean_object* v_const_610_){
_start:
{
lean_object* v___x_611_; 
v___x_611_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_609_, v_const_610_);
return v___x_611_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_const_elim(lean_object* v_motive_612_, lean_object* v_a_613_, lean_object* v_t_614_, lean_object* v_h_615_, lean_object* v_const_616_){
_start:
{
lean_object* v___x_617_; 
v___x_617_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_614_, v_const_616_);
return v___x_617_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_const_elim___boxed(lean_object* v_motive_618_, lean_object* v_a_619_, lean_object* v_t_620_, lean_object* v_h_621_, lean_object* v_const_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Std_Tactic_BVDecide_BVExpr_const_elim(v_motive_618_, v_a_619_, v_t_620_, v_h_621_, v_const_622_);
lean_dec(v_a_619_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_extract_elim___redArg(lean_object* v_t_624_, lean_object* v_extract_625_){
_start:
{
lean_object* v___x_626_; 
v___x_626_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_624_, v_extract_625_);
return v___x_626_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_extract_elim(lean_object* v_motive_627_, lean_object* v_a_628_, lean_object* v_t_629_, lean_object* v_h_630_, lean_object* v_extract_631_){
_start:
{
lean_object* v___x_632_; 
v___x_632_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_629_, v_extract_631_);
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_extract_elim___boxed(lean_object* v_motive_633_, lean_object* v_a_634_, lean_object* v_t_635_, lean_object* v_h_636_, lean_object* v_extract_637_){
_start:
{
lean_object* v_res_638_; 
v_res_638_ = l_Std_Tactic_BVDecide_BVExpr_extract_elim(v_motive_633_, v_a_634_, v_t_635_, v_h_636_, v_extract_637_);
lean_dec(v_a_634_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin_elim___redArg(lean_object* v_t_639_, lean_object* v_bin_640_){
_start:
{
lean_object* v___x_641_; 
v___x_641_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_639_, v_bin_640_);
return v___x_641_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin_elim(lean_object* v_motive_642_, lean_object* v_a_643_, lean_object* v_t_644_, lean_object* v_h_645_, lean_object* v_bin_646_){
_start:
{
lean_object* v___x_647_; 
v___x_647_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_644_, v_bin_646_);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin_elim___boxed(lean_object* v_motive_648_, lean_object* v_a_649_, lean_object* v_t_650_, lean_object* v_h_651_, lean_object* v_bin_652_){
_start:
{
lean_object* v_res_653_; 
v_res_653_ = l_Std_Tactic_BVDecide_BVExpr_bin_elim(v_motive_648_, v_a_649_, v_t_650_, v_h_651_, v_bin_652_);
lean_dec(v_a_649_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_un_elim___redArg(lean_object* v_t_654_, lean_object* v_un_655_){
_start:
{
lean_object* v___x_656_; 
v___x_656_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_654_, v_un_655_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_un_elim(lean_object* v_motive_657_, lean_object* v_a_658_, lean_object* v_t_659_, lean_object* v_h_660_, lean_object* v_un_661_){
_start:
{
lean_object* v___x_662_; 
v___x_662_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_659_, v_un_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_un_elim___boxed(lean_object* v_motive_663_, lean_object* v_a_664_, lean_object* v_t_665_, lean_object* v_h_666_, lean_object* v_un_667_){
_start:
{
lean_object* v_res_668_; 
v_res_668_ = l_Std_Tactic_BVDecide_BVExpr_un_elim(v_motive_663_, v_a_664_, v_t_665_, v_h_666_, v_un_667_);
lean_dec(v_a_664_);
return v_res_668_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append_elim___redArg(lean_object* v_t_669_, lean_object* v_append_670_){
_start:
{
lean_object* v___x_671_; 
v___x_671_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_669_, v_append_670_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append_elim(lean_object* v_motive_672_, lean_object* v_a_673_, lean_object* v_t_674_, lean_object* v_h_675_, lean_object* v_append_676_){
_start:
{
lean_object* v___x_677_; 
v___x_677_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_674_, v_append_676_);
return v___x_677_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append_elim___boxed(lean_object* v_motive_678_, lean_object* v_a_679_, lean_object* v_t_680_, lean_object* v_h_681_, lean_object* v_append_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l_Std_Tactic_BVDecide_BVExpr_append_elim(v_motive_678_, v_a_679_, v_t_680_, v_h_681_, v_append_682_);
lean_dec(v_a_679_);
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate_elim___redArg(lean_object* v_t_684_, lean_object* v_replicate_685_){
_start:
{
lean_object* v___x_686_; 
v___x_686_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_684_, v_replicate_685_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate_elim(lean_object* v_motive_687_, lean_object* v_a_688_, lean_object* v_t_689_, lean_object* v_h_690_, lean_object* v_replicate_691_){
_start:
{
lean_object* v___x_692_; 
v___x_692_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_689_, v_replicate_691_);
return v___x_692_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate_elim___boxed(lean_object* v_motive_693_, lean_object* v_a_694_, lean_object* v_t_695_, lean_object* v_h_696_, lean_object* v_replicate_697_){
_start:
{
lean_object* v_res_698_; 
v_res_698_ = l_Std_Tactic_BVDecide_BVExpr_replicate_elim(v_motive_693_, v_a_694_, v_t_695_, v_h_696_, v_replicate_697_);
lean_dec(v_a_694_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftLeft_elim___redArg(lean_object* v_t_699_, lean_object* v_shiftLeft_700_){
_start:
{
lean_object* v___x_701_; 
v___x_701_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_699_, v_shiftLeft_700_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftLeft_elim(lean_object* v_motive_702_, lean_object* v_a_703_, lean_object* v_t_704_, lean_object* v_h_705_, lean_object* v_shiftLeft_706_){
_start:
{
lean_object* v___x_707_; 
v___x_707_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_704_, v_shiftLeft_706_);
return v___x_707_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftLeft_elim___boxed(lean_object* v_motive_708_, lean_object* v_a_709_, lean_object* v_t_710_, lean_object* v_h_711_, lean_object* v_shiftLeft_712_){
_start:
{
lean_object* v_res_713_; 
v_res_713_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft_elim(v_motive_708_, v_a_709_, v_t_710_, v_h_711_, v_shiftLeft_712_);
lean_dec(v_a_709_);
return v_res_713_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftRight_elim___redArg(lean_object* v_t_714_, lean_object* v_shiftRight_715_){
_start:
{
lean_object* v___x_716_; 
v___x_716_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_714_, v_shiftRight_715_);
return v___x_716_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftRight_elim(lean_object* v_motive_717_, lean_object* v_a_718_, lean_object* v_t_719_, lean_object* v_h_720_, lean_object* v_shiftRight_721_){
_start:
{
lean_object* v___x_722_; 
v___x_722_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_719_, v_shiftRight_721_);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftRight_elim___boxed(lean_object* v_motive_723_, lean_object* v_a_724_, lean_object* v_t_725_, lean_object* v_h_726_, lean_object* v_shiftRight_727_){
_start:
{
lean_object* v_res_728_; 
v_res_728_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight_elim(v_motive_723_, v_a_724_, v_t_725_, v_h_726_, v_shiftRight_727_);
lean_dec(v_a_724_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_arithShiftRight_elim___redArg(lean_object* v_t_729_, lean_object* v_arithShiftRight_730_){
_start:
{
lean_object* v___x_731_; 
v___x_731_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_729_, v_arithShiftRight_730_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_arithShiftRight_elim(lean_object* v_motive_732_, lean_object* v_a_733_, lean_object* v_t_734_, lean_object* v_h_735_, lean_object* v_arithShiftRight_736_){
_start:
{
lean_object* v___x_737_; 
v___x_737_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_734_, v_arithShiftRight_736_);
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_arithShiftRight_elim___boxed(lean_object* v_motive_738_, lean_object* v_a_739_, lean_object* v_t_740_, lean_object* v_h_741_, lean_object* v_arithShiftRight_742_){
_start:
{
lean_object* v_res_743_; 
v_res_743_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight_elim(v_motive_738_, v_a_739_, v_t_740_, v_h_741_, v_arithShiftRight_742_);
lean_dec(v_a_739_);
return v_res_743_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_casesOn___override___redArg(lean_object* v_t_744_, lean_object* v_var_745_, lean_object* v_const_746_, lean_object* v_extract_747_, lean_object* v_bin_748_, lean_object* v_un_749_, lean_object* v_append_750_, lean_object* v_replicate_751_, lean_object* v_shiftLeft_752_, lean_object* v_shiftRight_753_, lean_object* v_arithShiftRight_754_){
_start:
{
switch(lean_obj_tag(v_t_744_))
{
case 0:
{
lean_object* v_w_755_; lean_object* v_idx_756_; lean_object* v___x_757_; 
lean_dec(v_arithShiftRight_754_);
lean_dec(v_shiftRight_753_);
lean_dec(v_shiftLeft_752_);
lean_dec(v_replicate_751_);
lean_dec(v_append_750_);
lean_dec(v_un_749_);
lean_dec(v_bin_748_);
lean_dec(v_extract_747_);
lean_dec(v_const_746_);
v_w_755_ = lean_ctor_get(v_t_744_, 0);
lean_inc(v_w_755_);
v_idx_756_ = lean_ctor_get(v_t_744_, 1);
lean_inc(v_idx_756_);
lean_dec_ref_known(v_t_744_, 2);
v___x_757_ = lean_apply_2(v_var_745_, v_w_755_, v_idx_756_);
return v___x_757_;
}
case 1:
{
lean_object* v_w_758_; lean_object* v_val_759_; lean_object* v___x_760_; 
lean_dec(v_arithShiftRight_754_);
lean_dec(v_shiftRight_753_);
lean_dec(v_shiftLeft_752_);
lean_dec(v_replicate_751_);
lean_dec(v_append_750_);
lean_dec(v_un_749_);
lean_dec(v_bin_748_);
lean_dec(v_extract_747_);
lean_dec(v_var_745_);
v_w_758_ = lean_ctor_get(v_t_744_, 0);
lean_inc(v_w_758_);
v_val_759_ = lean_ctor_get(v_t_744_, 1);
lean_inc(v_val_759_);
lean_dec_ref_known(v_t_744_, 2);
v___x_760_ = lean_apply_2(v_const_746_, v_w_758_, v_val_759_);
return v___x_760_;
}
case 2:
{
lean_object* v_w_761_; lean_object* v_start_762_; lean_object* v_len_763_; lean_object* v_expr_764_; lean_object* v___x_765_; 
lean_dec(v_arithShiftRight_754_);
lean_dec(v_shiftRight_753_);
lean_dec(v_shiftLeft_752_);
lean_dec(v_replicate_751_);
lean_dec(v_append_750_);
lean_dec(v_un_749_);
lean_dec(v_bin_748_);
lean_dec(v_const_746_);
lean_dec(v_var_745_);
v_w_761_ = lean_ctor_get(v_t_744_, 0);
lean_inc(v_w_761_);
v_start_762_ = lean_ctor_get(v_t_744_, 1);
lean_inc(v_start_762_);
v_len_763_ = lean_ctor_get(v_t_744_, 2);
lean_inc(v_len_763_);
v_expr_764_ = lean_ctor_get(v_t_744_, 3);
lean_inc_ref(v_expr_764_);
lean_dec_ref_known(v_t_744_, 4);
v___x_765_ = lean_apply_4(v_extract_747_, v_w_761_, v_start_762_, v_len_763_, v_expr_764_);
return v___x_765_;
}
case 3:
{
lean_object* v_w_766_; lean_object* v_lhs_767_; uint8_t v_op_768_; lean_object* v_rhs_769_; lean_object* v___x_770_; lean_object* v___x_771_; 
lean_dec(v_arithShiftRight_754_);
lean_dec(v_shiftRight_753_);
lean_dec(v_shiftLeft_752_);
lean_dec(v_replicate_751_);
lean_dec(v_append_750_);
lean_dec(v_un_749_);
lean_dec(v_extract_747_);
lean_dec(v_const_746_);
lean_dec(v_var_745_);
v_w_766_ = lean_ctor_get(v_t_744_, 0);
lean_inc(v_w_766_);
v_lhs_767_ = lean_ctor_get(v_t_744_, 1);
lean_inc_ref(v_lhs_767_);
v_op_768_ = lean_ctor_get_uint8(v_t_744_, sizeof(void*)*3 + 8);
v_rhs_769_ = lean_ctor_get(v_t_744_, 2);
lean_inc_ref(v_rhs_769_);
lean_dec_ref_known(v_t_744_, 3);
v___x_770_ = lean_box(v_op_768_);
v___x_771_ = lean_apply_4(v_bin_748_, v_w_766_, v_lhs_767_, v___x_770_, v_rhs_769_);
return v___x_771_;
}
case 4:
{
lean_object* v_w_772_; lean_object* v_op_773_; lean_object* v_operand_774_; lean_object* v___x_775_; 
lean_dec(v_arithShiftRight_754_);
lean_dec(v_shiftRight_753_);
lean_dec(v_shiftLeft_752_);
lean_dec(v_replicate_751_);
lean_dec(v_append_750_);
lean_dec(v_bin_748_);
lean_dec(v_extract_747_);
lean_dec(v_const_746_);
lean_dec(v_var_745_);
v_w_772_ = lean_ctor_get(v_t_744_, 0);
lean_inc(v_w_772_);
v_op_773_ = lean_ctor_get(v_t_744_, 1);
lean_inc(v_op_773_);
v_operand_774_ = lean_ctor_get(v_t_744_, 2);
lean_inc_ref(v_operand_774_);
lean_dec_ref_known(v_t_744_, 3);
v___x_775_ = lean_apply_3(v_un_749_, v_w_772_, v_op_773_, v_operand_774_);
return v___x_775_;
}
case 5:
{
lean_object* v_l_776_; lean_object* v_r_777_; lean_object* v_w_778_; lean_object* v_lhs_779_; lean_object* v_rhs_780_; lean_object* v___x_781_; 
lean_dec(v_arithShiftRight_754_);
lean_dec(v_shiftRight_753_);
lean_dec(v_shiftLeft_752_);
lean_dec(v_replicate_751_);
lean_dec(v_un_749_);
lean_dec(v_bin_748_);
lean_dec(v_extract_747_);
lean_dec(v_const_746_);
lean_dec(v_var_745_);
v_l_776_ = lean_ctor_get(v_t_744_, 0);
lean_inc(v_l_776_);
v_r_777_ = lean_ctor_get(v_t_744_, 1);
lean_inc(v_r_777_);
v_w_778_ = lean_ctor_get(v_t_744_, 2);
lean_inc(v_w_778_);
v_lhs_779_ = lean_ctor_get(v_t_744_, 3);
lean_inc_ref(v_lhs_779_);
v_rhs_780_ = lean_ctor_get(v_t_744_, 4);
lean_inc_ref(v_rhs_780_);
lean_dec_ref_known(v_t_744_, 5);
v___x_781_ = lean_apply_6(v_append_750_, v_l_776_, v_r_777_, v_w_778_, v_lhs_779_, v_rhs_780_, lean_box(0));
return v___x_781_;
}
case 6:
{
lean_object* v_w_782_; lean_object* v_w_x27_783_; lean_object* v_n_784_; lean_object* v_expr_785_; lean_object* v___x_786_; 
lean_dec(v_arithShiftRight_754_);
lean_dec(v_shiftRight_753_);
lean_dec(v_shiftLeft_752_);
lean_dec(v_append_750_);
lean_dec(v_un_749_);
lean_dec(v_bin_748_);
lean_dec(v_extract_747_);
lean_dec(v_const_746_);
lean_dec(v_var_745_);
v_w_782_ = lean_ctor_get(v_t_744_, 0);
lean_inc(v_w_782_);
v_w_x27_783_ = lean_ctor_get(v_t_744_, 1);
lean_inc(v_w_x27_783_);
v_n_784_ = lean_ctor_get(v_t_744_, 2);
lean_inc(v_n_784_);
v_expr_785_ = lean_ctor_get(v_t_744_, 3);
lean_inc_ref(v_expr_785_);
lean_dec_ref_known(v_t_744_, 4);
v___x_786_ = lean_apply_5(v_replicate_751_, v_w_782_, v_w_x27_783_, v_n_784_, v_expr_785_, lean_box(0));
return v___x_786_;
}
case 7:
{
lean_object* v_m_787_; lean_object* v_n_788_; lean_object* v_lhs_789_; lean_object* v_rhs_790_; lean_object* v___x_791_; 
lean_dec(v_arithShiftRight_754_);
lean_dec(v_shiftRight_753_);
lean_dec(v_replicate_751_);
lean_dec(v_append_750_);
lean_dec(v_un_749_);
lean_dec(v_bin_748_);
lean_dec(v_extract_747_);
lean_dec(v_const_746_);
lean_dec(v_var_745_);
v_m_787_ = lean_ctor_get(v_t_744_, 0);
lean_inc(v_m_787_);
v_n_788_ = lean_ctor_get(v_t_744_, 1);
lean_inc(v_n_788_);
v_lhs_789_ = lean_ctor_get(v_t_744_, 2);
lean_inc_ref(v_lhs_789_);
v_rhs_790_ = lean_ctor_get(v_t_744_, 3);
lean_inc_ref(v_rhs_790_);
lean_dec_ref_known(v_t_744_, 4);
v___x_791_ = lean_apply_4(v_shiftLeft_752_, v_m_787_, v_n_788_, v_lhs_789_, v_rhs_790_);
return v___x_791_;
}
case 8:
{
lean_object* v_m_792_; lean_object* v_n_793_; lean_object* v_lhs_794_; lean_object* v_rhs_795_; lean_object* v___x_796_; 
lean_dec(v_arithShiftRight_754_);
lean_dec(v_shiftLeft_752_);
lean_dec(v_replicate_751_);
lean_dec(v_append_750_);
lean_dec(v_un_749_);
lean_dec(v_bin_748_);
lean_dec(v_extract_747_);
lean_dec(v_const_746_);
lean_dec(v_var_745_);
v_m_792_ = lean_ctor_get(v_t_744_, 0);
lean_inc(v_m_792_);
v_n_793_ = lean_ctor_get(v_t_744_, 1);
lean_inc(v_n_793_);
v_lhs_794_ = lean_ctor_get(v_t_744_, 2);
lean_inc_ref(v_lhs_794_);
v_rhs_795_ = lean_ctor_get(v_t_744_, 3);
lean_inc_ref(v_rhs_795_);
lean_dec_ref_known(v_t_744_, 4);
v___x_796_ = lean_apply_4(v_shiftRight_753_, v_m_792_, v_n_793_, v_lhs_794_, v_rhs_795_);
return v___x_796_;
}
default: 
{
lean_object* v_m_797_; lean_object* v_n_798_; lean_object* v_lhs_799_; lean_object* v_rhs_800_; lean_object* v___x_801_; 
lean_dec(v_shiftRight_753_);
lean_dec(v_shiftLeft_752_);
lean_dec(v_replicate_751_);
lean_dec(v_append_750_);
lean_dec(v_un_749_);
lean_dec(v_bin_748_);
lean_dec(v_extract_747_);
lean_dec(v_const_746_);
lean_dec(v_var_745_);
v_m_797_ = lean_ctor_get(v_t_744_, 0);
lean_inc(v_m_797_);
v_n_798_ = lean_ctor_get(v_t_744_, 1);
lean_inc(v_n_798_);
v_lhs_799_ = lean_ctor_get(v_t_744_, 2);
lean_inc_ref(v_lhs_799_);
v_rhs_800_ = lean_ctor_get(v_t_744_, 3);
lean_inc_ref(v_rhs_800_);
lean_dec_ref_known(v_t_744_, 4);
v___x_801_ = lean_apply_4(v_arithShiftRight_754_, v_m_797_, v_n_798_, v_lhs_799_, v_rhs_800_);
return v___x_801_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_casesOn___override(lean_object* v_motive_802_, lean_object* v_a_803_, lean_object* v_t_804_, lean_object* v_var_805_, lean_object* v_const_806_, lean_object* v_extract_807_, lean_object* v_bin_808_, lean_object* v_un_809_, lean_object* v_append_810_, lean_object* v_replicate_811_, lean_object* v_shiftLeft_812_, lean_object* v_shiftRight_813_, lean_object* v_arithShiftRight_814_){
_start:
{
switch(lean_obj_tag(v_t_804_))
{
case 0:
{
lean_object* v_w_815_; lean_object* v_idx_816_; lean_object* v___x_817_; 
lean_dec(v_arithShiftRight_814_);
lean_dec(v_shiftRight_813_);
lean_dec(v_shiftLeft_812_);
lean_dec(v_replicate_811_);
lean_dec(v_append_810_);
lean_dec(v_un_809_);
lean_dec(v_bin_808_);
lean_dec(v_extract_807_);
lean_dec(v_const_806_);
v_w_815_ = lean_ctor_get(v_t_804_, 0);
lean_inc(v_w_815_);
v_idx_816_ = lean_ctor_get(v_t_804_, 1);
lean_inc(v_idx_816_);
lean_dec_ref_known(v_t_804_, 2);
v___x_817_ = lean_apply_2(v_var_805_, v_w_815_, v_idx_816_);
return v___x_817_;
}
case 1:
{
lean_object* v_w_818_; lean_object* v_val_819_; lean_object* v___x_820_; 
lean_dec(v_arithShiftRight_814_);
lean_dec(v_shiftRight_813_);
lean_dec(v_shiftLeft_812_);
lean_dec(v_replicate_811_);
lean_dec(v_append_810_);
lean_dec(v_un_809_);
lean_dec(v_bin_808_);
lean_dec(v_extract_807_);
lean_dec(v_var_805_);
v_w_818_ = lean_ctor_get(v_t_804_, 0);
lean_inc(v_w_818_);
v_val_819_ = lean_ctor_get(v_t_804_, 1);
lean_inc(v_val_819_);
lean_dec_ref_known(v_t_804_, 2);
v___x_820_ = lean_apply_2(v_const_806_, v_w_818_, v_val_819_);
return v___x_820_;
}
case 2:
{
lean_object* v_w_821_; lean_object* v_start_822_; lean_object* v_len_823_; lean_object* v_expr_824_; lean_object* v___x_825_; 
lean_dec(v_arithShiftRight_814_);
lean_dec(v_shiftRight_813_);
lean_dec(v_shiftLeft_812_);
lean_dec(v_replicate_811_);
lean_dec(v_append_810_);
lean_dec(v_un_809_);
lean_dec(v_bin_808_);
lean_dec(v_const_806_);
lean_dec(v_var_805_);
v_w_821_ = lean_ctor_get(v_t_804_, 0);
lean_inc(v_w_821_);
v_start_822_ = lean_ctor_get(v_t_804_, 1);
lean_inc(v_start_822_);
v_len_823_ = lean_ctor_get(v_t_804_, 2);
lean_inc(v_len_823_);
v_expr_824_ = lean_ctor_get(v_t_804_, 3);
lean_inc_ref(v_expr_824_);
lean_dec_ref_known(v_t_804_, 4);
v___x_825_ = lean_apply_4(v_extract_807_, v_w_821_, v_start_822_, v_len_823_, v_expr_824_);
return v___x_825_;
}
case 3:
{
lean_object* v_w_826_; lean_object* v_lhs_827_; uint8_t v_op_828_; lean_object* v_rhs_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
lean_dec(v_arithShiftRight_814_);
lean_dec(v_shiftRight_813_);
lean_dec(v_shiftLeft_812_);
lean_dec(v_replicate_811_);
lean_dec(v_append_810_);
lean_dec(v_un_809_);
lean_dec(v_extract_807_);
lean_dec(v_const_806_);
lean_dec(v_var_805_);
v_w_826_ = lean_ctor_get(v_t_804_, 0);
lean_inc(v_w_826_);
v_lhs_827_ = lean_ctor_get(v_t_804_, 1);
lean_inc_ref(v_lhs_827_);
v_op_828_ = lean_ctor_get_uint8(v_t_804_, sizeof(void*)*3 + 8);
v_rhs_829_ = lean_ctor_get(v_t_804_, 2);
lean_inc_ref(v_rhs_829_);
lean_dec_ref_known(v_t_804_, 3);
v___x_830_ = lean_box(v_op_828_);
v___x_831_ = lean_apply_4(v_bin_808_, v_w_826_, v_lhs_827_, v___x_830_, v_rhs_829_);
return v___x_831_;
}
case 4:
{
lean_object* v_w_832_; lean_object* v_op_833_; lean_object* v_operand_834_; lean_object* v___x_835_; 
lean_dec(v_arithShiftRight_814_);
lean_dec(v_shiftRight_813_);
lean_dec(v_shiftLeft_812_);
lean_dec(v_replicate_811_);
lean_dec(v_append_810_);
lean_dec(v_bin_808_);
lean_dec(v_extract_807_);
lean_dec(v_const_806_);
lean_dec(v_var_805_);
v_w_832_ = lean_ctor_get(v_t_804_, 0);
lean_inc(v_w_832_);
v_op_833_ = lean_ctor_get(v_t_804_, 1);
lean_inc(v_op_833_);
v_operand_834_ = lean_ctor_get(v_t_804_, 2);
lean_inc_ref(v_operand_834_);
lean_dec_ref_known(v_t_804_, 3);
v___x_835_ = lean_apply_3(v_un_809_, v_w_832_, v_op_833_, v_operand_834_);
return v___x_835_;
}
case 5:
{
lean_object* v_l_836_; lean_object* v_r_837_; lean_object* v_w_838_; lean_object* v_lhs_839_; lean_object* v_rhs_840_; lean_object* v___x_841_; 
lean_dec(v_arithShiftRight_814_);
lean_dec(v_shiftRight_813_);
lean_dec(v_shiftLeft_812_);
lean_dec(v_replicate_811_);
lean_dec(v_un_809_);
lean_dec(v_bin_808_);
lean_dec(v_extract_807_);
lean_dec(v_const_806_);
lean_dec(v_var_805_);
v_l_836_ = lean_ctor_get(v_t_804_, 0);
lean_inc(v_l_836_);
v_r_837_ = lean_ctor_get(v_t_804_, 1);
lean_inc(v_r_837_);
v_w_838_ = lean_ctor_get(v_t_804_, 2);
lean_inc(v_w_838_);
v_lhs_839_ = lean_ctor_get(v_t_804_, 3);
lean_inc_ref(v_lhs_839_);
v_rhs_840_ = lean_ctor_get(v_t_804_, 4);
lean_inc_ref(v_rhs_840_);
lean_dec_ref_known(v_t_804_, 5);
v___x_841_ = lean_apply_6(v_append_810_, v_l_836_, v_r_837_, v_w_838_, v_lhs_839_, v_rhs_840_, lean_box(0));
return v___x_841_;
}
case 6:
{
lean_object* v_w_842_; lean_object* v_w_x27_843_; lean_object* v_n_844_; lean_object* v_expr_845_; lean_object* v___x_846_; 
lean_dec(v_arithShiftRight_814_);
lean_dec(v_shiftRight_813_);
lean_dec(v_shiftLeft_812_);
lean_dec(v_append_810_);
lean_dec(v_un_809_);
lean_dec(v_bin_808_);
lean_dec(v_extract_807_);
lean_dec(v_const_806_);
lean_dec(v_var_805_);
v_w_842_ = lean_ctor_get(v_t_804_, 0);
lean_inc(v_w_842_);
v_w_x27_843_ = lean_ctor_get(v_t_804_, 1);
lean_inc(v_w_x27_843_);
v_n_844_ = lean_ctor_get(v_t_804_, 2);
lean_inc(v_n_844_);
v_expr_845_ = lean_ctor_get(v_t_804_, 3);
lean_inc_ref(v_expr_845_);
lean_dec_ref_known(v_t_804_, 4);
v___x_846_ = lean_apply_5(v_replicate_811_, v_w_842_, v_w_x27_843_, v_n_844_, v_expr_845_, lean_box(0));
return v___x_846_;
}
case 7:
{
lean_object* v_m_847_; lean_object* v_n_848_; lean_object* v_lhs_849_; lean_object* v_rhs_850_; lean_object* v___x_851_; 
lean_dec(v_arithShiftRight_814_);
lean_dec(v_shiftRight_813_);
lean_dec(v_replicate_811_);
lean_dec(v_append_810_);
lean_dec(v_un_809_);
lean_dec(v_bin_808_);
lean_dec(v_extract_807_);
lean_dec(v_const_806_);
lean_dec(v_var_805_);
v_m_847_ = lean_ctor_get(v_t_804_, 0);
lean_inc(v_m_847_);
v_n_848_ = lean_ctor_get(v_t_804_, 1);
lean_inc(v_n_848_);
v_lhs_849_ = lean_ctor_get(v_t_804_, 2);
lean_inc_ref(v_lhs_849_);
v_rhs_850_ = lean_ctor_get(v_t_804_, 3);
lean_inc_ref(v_rhs_850_);
lean_dec_ref_known(v_t_804_, 4);
v___x_851_ = lean_apply_4(v_shiftLeft_812_, v_m_847_, v_n_848_, v_lhs_849_, v_rhs_850_);
return v___x_851_;
}
case 8:
{
lean_object* v_m_852_; lean_object* v_n_853_; lean_object* v_lhs_854_; lean_object* v_rhs_855_; lean_object* v___x_856_; 
lean_dec(v_arithShiftRight_814_);
lean_dec(v_shiftLeft_812_);
lean_dec(v_replicate_811_);
lean_dec(v_append_810_);
lean_dec(v_un_809_);
lean_dec(v_bin_808_);
lean_dec(v_extract_807_);
lean_dec(v_const_806_);
lean_dec(v_var_805_);
v_m_852_ = lean_ctor_get(v_t_804_, 0);
lean_inc(v_m_852_);
v_n_853_ = lean_ctor_get(v_t_804_, 1);
lean_inc(v_n_853_);
v_lhs_854_ = lean_ctor_get(v_t_804_, 2);
lean_inc_ref(v_lhs_854_);
v_rhs_855_ = lean_ctor_get(v_t_804_, 3);
lean_inc_ref(v_rhs_855_);
lean_dec_ref_known(v_t_804_, 4);
v___x_856_ = lean_apply_4(v_shiftRight_813_, v_m_852_, v_n_853_, v_lhs_854_, v_rhs_855_);
return v___x_856_;
}
default: 
{
lean_object* v_m_857_; lean_object* v_n_858_; lean_object* v_lhs_859_; lean_object* v_rhs_860_; lean_object* v___x_861_; 
lean_dec(v_shiftRight_813_);
lean_dec(v_shiftLeft_812_);
lean_dec(v_replicate_811_);
lean_dec(v_append_810_);
lean_dec(v_un_809_);
lean_dec(v_bin_808_);
lean_dec(v_extract_807_);
lean_dec(v_const_806_);
lean_dec(v_var_805_);
v_m_857_ = lean_ctor_get(v_t_804_, 0);
lean_inc(v_m_857_);
v_n_858_ = lean_ctor_get(v_t_804_, 1);
lean_inc(v_n_858_);
v_lhs_859_ = lean_ctor_get(v_t_804_, 2);
lean_inc_ref(v_lhs_859_);
v_rhs_860_ = lean_ctor_get(v_t_804_, 3);
lean_inc_ref(v_rhs_860_);
lean_dec_ref_known(v_t_804_, 4);
v___x_861_ = lean_apply_4(v_arithShiftRight_814_, v_m_857_, v_n_858_, v_lhs_859_, v_rhs_860_);
return v___x_861_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_casesOn___override___boxed(lean_object* v_motive_862_, lean_object* v_a_863_, lean_object* v_t_864_, lean_object* v_var_865_, lean_object* v_const_866_, lean_object* v_extract_867_, lean_object* v_bin_868_, lean_object* v_un_869_, lean_object* v_append_870_, lean_object* v_replicate_871_, lean_object* v_shiftLeft_872_, lean_object* v_shiftRight_873_, lean_object* v_arithShiftRight_874_){
_start:
{
lean_object* v_res_875_; 
v_res_875_ = l_Std_Tactic_BVDecide_BVExpr_casesOn___override(v_motive_862_, v_a_863_, v_t_864_, v_var_865_, v_const_866_, v_extract_867_, v_bin_868_, v_un_869_, v_append_870_, v_replicate_871_, v_shiftLeft_872_, v_shiftRight_873_, v_arithShiftRight_874_);
lean_dec(v_a_863_);
return v_res_875_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_var___override(lean_object* v_w_876_, lean_object* v_idx_877_){
_start:
{
uint64_t v___x_878_; uint64_t v___x_879_; uint64_t v___x_880_; uint64_t v___x_881_; uint64_t v___x_882_; lean_object* v___x_883_; 
v___x_878_ = 5ULL;
v___x_879_ = lean_uint64_of_nat(v_w_876_);
v___x_880_ = lean_uint64_of_nat(v_idx_877_);
v___x_881_ = lean_uint64_mix_hash(v___x_879_, v___x_880_);
v___x_882_ = lean_uint64_mix_hash(v___x_878_, v___x_881_);
v___x_883_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_883_, 0, v_w_876_);
lean_ctor_set(v___x_883_, 1, v_idx_877_);
lean_ctor_set_uint64(v___x_883_, sizeof(void*)*2, v___x_882_);
return v___x_883_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_const___override(lean_object* v_w_884_, lean_object* v_val_885_){
_start:
{
uint64_t v___x_886_; uint64_t v___x_887_; uint64_t v___x_888_; uint64_t v___x_889_; uint64_t v___x_890_; lean_object* v___x_891_; 
v___x_886_ = 7ULL;
v___x_887_ = lean_uint64_of_nat(v_w_884_);
v___x_888_ = l_BitVec_hash(v_w_884_, v_val_885_);
v___x_889_ = lean_uint64_mix_hash(v___x_887_, v___x_888_);
v___x_890_ = lean_uint64_mix_hash(v___x_886_, v___x_889_);
v___x_891_ = lean_alloc_ctor(1, 2, 8);
lean_ctor_set(v___x_891_, 0, v_w_884_);
lean_ctor_set(v___x_891_, 1, v_val_885_);
lean_ctor_set_uint64(v___x_891_, sizeof(void*)*2, v___x_890_);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_extract___override(lean_object* v_w_892_, lean_object* v_start_893_, lean_object* v_len_894_, lean_object* v_expr_895_){
_start:
{
uint64_t v___x_896_; uint64_t v___x_897_; uint64_t v___x_898_; uint64_t v___y_900_; 
v___x_896_ = 11ULL;
v___x_897_ = lean_uint64_of_nat(v_start_893_);
v___x_898_ = lean_uint64_of_nat(v_len_894_);
switch(lean_obj_tag(v_expr_895_))
{
case 0:
{
uint64_t v_hashCode_905_; 
v_hashCode_905_ = lean_ctor_get_uint64(v_expr_895_, sizeof(void*)*2);
v___y_900_ = v_hashCode_905_;
goto v___jp_899_;
}
case 1:
{
uint64_t v_hashCode_906_; 
v_hashCode_906_ = lean_ctor_get_uint64(v_expr_895_, sizeof(void*)*2);
v___y_900_ = v_hashCode_906_;
goto v___jp_899_;
}
case 3:
{
uint64_t v_hashCode_907_; 
v_hashCode_907_ = lean_ctor_get_uint64(v_expr_895_, sizeof(void*)*3);
v___y_900_ = v_hashCode_907_;
goto v___jp_899_;
}
case 4:
{
uint64_t v_hashCode_908_; 
v_hashCode_908_ = lean_ctor_get_uint64(v_expr_895_, sizeof(void*)*3);
v___y_900_ = v_hashCode_908_;
goto v___jp_899_;
}
case 5:
{
uint64_t v_hashCode_909_; 
v_hashCode_909_ = lean_ctor_get_uint64(v_expr_895_, sizeof(void*)*5);
v___y_900_ = v_hashCode_909_;
goto v___jp_899_;
}
default: 
{
uint64_t v_hashCode_910_; 
v_hashCode_910_ = lean_ctor_get_uint64(v_expr_895_, sizeof(void*)*4);
v___y_900_ = v_hashCode_910_;
goto v___jp_899_;
}
}
v___jp_899_:
{
uint64_t v___x_901_; uint64_t v___x_902_; uint64_t v___x_903_; lean_object* v___x_904_; 
v___x_901_ = lean_uint64_mix_hash(v___x_898_, v___y_900_);
v___x_902_ = lean_uint64_mix_hash(v___x_897_, v___x_901_);
v___x_903_ = lean_uint64_mix_hash(v___x_896_, v___x_902_);
v___x_904_ = lean_alloc_ctor(2, 4, 8);
lean_ctor_set(v___x_904_, 0, v_w_892_);
lean_ctor_set(v___x_904_, 1, v_start_893_);
lean_ctor_set(v___x_904_, 2, v_len_894_);
lean_ctor_set(v___x_904_, 3, v_expr_895_);
lean_ctor_set_uint64(v___x_904_, sizeof(void*)*4, v___x_903_);
return v___x_904_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin___override(lean_object* v_w_911_, lean_object* v_lhs_912_, uint8_t v_op_913_, lean_object* v_rhs_914_){
_start:
{
uint64_t v___x_915_; uint64_t v___x_916_; uint64_t v___y_918_; uint64_t v___y_919_; uint64_t v___y_920_; uint64_t v___y_927_; 
v___x_915_ = 13ULL;
v___x_916_ = lean_uint64_of_nat(v_w_911_);
switch(lean_obj_tag(v_lhs_912_))
{
case 0:
{
uint64_t v_hashCode_935_; 
v_hashCode_935_ = lean_ctor_get_uint64(v_lhs_912_, sizeof(void*)*2);
v___y_927_ = v_hashCode_935_;
goto v___jp_926_;
}
case 1:
{
uint64_t v_hashCode_936_; 
v_hashCode_936_ = lean_ctor_get_uint64(v_lhs_912_, sizeof(void*)*2);
v___y_927_ = v_hashCode_936_;
goto v___jp_926_;
}
case 3:
{
uint64_t v_hashCode_937_; 
v_hashCode_937_ = lean_ctor_get_uint64(v_lhs_912_, sizeof(void*)*3);
v___y_927_ = v_hashCode_937_;
goto v___jp_926_;
}
case 4:
{
uint64_t v_hashCode_938_; 
v_hashCode_938_ = lean_ctor_get_uint64(v_lhs_912_, sizeof(void*)*3);
v___y_927_ = v_hashCode_938_;
goto v___jp_926_;
}
case 5:
{
uint64_t v_hashCode_939_; 
v_hashCode_939_ = lean_ctor_get_uint64(v_lhs_912_, sizeof(void*)*5);
v___y_927_ = v_hashCode_939_;
goto v___jp_926_;
}
default: 
{
uint64_t v_hashCode_940_; 
v_hashCode_940_ = lean_ctor_get_uint64(v_lhs_912_, sizeof(void*)*4);
v___y_927_ = v_hashCode_940_;
goto v___jp_926_;
}
}
v___jp_917_:
{
uint64_t v___x_921_; uint64_t v___x_922_; uint64_t v___x_923_; uint64_t v___x_924_; lean_object* v___x_925_; 
v___x_921_ = lean_uint64_mix_hash(v___y_918_, v___y_920_);
v___x_922_ = lean_uint64_mix_hash(v___y_919_, v___x_921_);
v___x_923_ = lean_uint64_mix_hash(v___x_916_, v___x_922_);
v___x_924_ = lean_uint64_mix_hash(v___x_915_, v___x_923_);
v___x_925_ = lean_alloc_ctor(3, 3, 9);
lean_ctor_set(v___x_925_, 0, v_w_911_);
lean_ctor_set(v___x_925_, 1, v_lhs_912_);
lean_ctor_set(v___x_925_, 2, v_rhs_914_);
lean_ctor_set_uint64(v___x_925_, sizeof(void*)*3, v___x_924_);
lean_ctor_set_uint8(v___x_925_, sizeof(void*)*3 + 8, v_op_913_);
return v___x_925_;
}
v___jp_926_:
{
uint64_t v___x_928_; 
v___x_928_ = l_Std_Tactic_BVDecide_instHashableBVBinOp_hash(v_op_913_);
switch(lean_obj_tag(v_rhs_914_))
{
case 0:
{
uint64_t v_hashCode_929_; 
v_hashCode_929_ = lean_ctor_get_uint64(v_rhs_914_, sizeof(void*)*2);
v___y_918_ = v___x_928_;
v___y_919_ = v___y_927_;
v___y_920_ = v_hashCode_929_;
goto v___jp_917_;
}
case 1:
{
uint64_t v_hashCode_930_; 
v_hashCode_930_ = lean_ctor_get_uint64(v_rhs_914_, sizeof(void*)*2);
v___y_918_ = v___x_928_;
v___y_919_ = v___y_927_;
v___y_920_ = v_hashCode_930_;
goto v___jp_917_;
}
case 3:
{
uint64_t v_hashCode_931_; 
v_hashCode_931_ = lean_ctor_get_uint64(v_rhs_914_, sizeof(void*)*3);
v___y_918_ = v___x_928_;
v___y_919_ = v___y_927_;
v___y_920_ = v_hashCode_931_;
goto v___jp_917_;
}
case 4:
{
uint64_t v_hashCode_932_; 
v_hashCode_932_ = lean_ctor_get_uint64(v_rhs_914_, sizeof(void*)*3);
v___y_918_ = v___x_928_;
v___y_919_ = v___y_927_;
v___y_920_ = v_hashCode_932_;
goto v___jp_917_;
}
case 5:
{
uint64_t v_hashCode_933_; 
v_hashCode_933_ = lean_ctor_get_uint64(v_rhs_914_, sizeof(void*)*5);
v___y_918_ = v___x_928_;
v___y_919_ = v___y_927_;
v___y_920_ = v_hashCode_933_;
goto v___jp_917_;
}
default: 
{
uint64_t v_hashCode_934_; 
v_hashCode_934_ = lean_ctor_get_uint64(v_rhs_914_, sizeof(void*)*4);
v___y_918_ = v___x_928_;
v___y_919_ = v___y_927_;
v___y_920_ = v_hashCode_934_;
goto v___jp_917_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin___override___boxed(lean_object* v_w_941_, lean_object* v_lhs_942_, lean_object* v_op_943_, lean_object* v_rhs_944_){
_start:
{
uint8_t v_op_boxed_945_; lean_object* v_res_946_; 
v_op_boxed_945_ = lean_unbox(v_op_943_);
v_res_946_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_w_941_, v_lhs_942_, v_op_boxed_945_, v_rhs_944_);
return v_res_946_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_un___override(lean_object* v_w_947_, lean_object* v_op_948_, lean_object* v_operand_949_){
_start:
{
uint64_t v___x_950_; uint64_t v___x_951_; uint64_t v___x_952_; uint64_t v___y_954_; 
v___x_950_ = 17ULL;
v___x_951_ = lean_uint64_of_nat(v_w_947_);
v___x_952_ = l_Std_Tactic_BVDecide_instHashableBVUnOp_hash(v_op_948_);
switch(lean_obj_tag(v_operand_949_))
{
case 0:
{
uint64_t v_hashCode_959_; 
v_hashCode_959_ = lean_ctor_get_uint64(v_operand_949_, sizeof(void*)*2);
v___y_954_ = v_hashCode_959_;
goto v___jp_953_;
}
case 1:
{
uint64_t v_hashCode_960_; 
v_hashCode_960_ = lean_ctor_get_uint64(v_operand_949_, sizeof(void*)*2);
v___y_954_ = v_hashCode_960_;
goto v___jp_953_;
}
case 3:
{
uint64_t v_hashCode_961_; 
v_hashCode_961_ = lean_ctor_get_uint64(v_operand_949_, sizeof(void*)*3);
v___y_954_ = v_hashCode_961_;
goto v___jp_953_;
}
case 4:
{
uint64_t v_hashCode_962_; 
v_hashCode_962_ = lean_ctor_get_uint64(v_operand_949_, sizeof(void*)*3);
v___y_954_ = v_hashCode_962_;
goto v___jp_953_;
}
case 5:
{
uint64_t v_hashCode_963_; 
v_hashCode_963_ = lean_ctor_get_uint64(v_operand_949_, sizeof(void*)*5);
v___y_954_ = v_hashCode_963_;
goto v___jp_953_;
}
default: 
{
uint64_t v_hashCode_964_; 
v_hashCode_964_ = lean_ctor_get_uint64(v_operand_949_, sizeof(void*)*4);
v___y_954_ = v_hashCode_964_;
goto v___jp_953_;
}
}
v___jp_953_:
{
uint64_t v___x_955_; uint64_t v___x_956_; uint64_t v___x_957_; lean_object* v___x_958_; 
v___x_955_ = lean_uint64_mix_hash(v___x_952_, v___y_954_);
v___x_956_ = lean_uint64_mix_hash(v___x_951_, v___x_955_);
v___x_957_ = lean_uint64_mix_hash(v___x_950_, v___x_956_);
v___x_958_ = lean_alloc_ctor(4, 3, 8);
lean_ctor_set(v___x_958_, 0, v_w_947_);
lean_ctor_set(v___x_958_, 1, v_op_948_);
lean_ctor_set(v___x_958_, 2, v_operand_949_);
lean_ctor_set_uint64(v___x_958_, sizeof(void*)*3, v___x_957_);
return v___x_958_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(lean_object* v_l_965_, lean_object* v_r_966_, lean_object* v_w_967_, lean_object* v_lhs_968_, lean_object* v_rhs_969_){
_start:
{
uint64_t v___x_970_; uint64_t v___x_971_; uint64_t v___y_973_; uint64_t v___y_974_; uint64_t v___y_980_; 
v___x_970_ = 19ULL;
v___x_971_ = lean_uint64_of_nat(v_w_967_);
switch(lean_obj_tag(v_lhs_968_))
{
case 0:
{
uint64_t v_hashCode_987_; 
v_hashCode_987_ = lean_ctor_get_uint64(v_lhs_968_, sizeof(void*)*2);
v___y_980_ = v_hashCode_987_;
goto v___jp_979_;
}
case 1:
{
uint64_t v_hashCode_988_; 
v_hashCode_988_ = lean_ctor_get_uint64(v_lhs_968_, sizeof(void*)*2);
v___y_980_ = v_hashCode_988_;
goto v___jp_979_;
}
case 3:
{
uint64_t v_hashCode_989_; 
v_hashCode_989_ = lean_ctor_get_uint64(v_lhs_968_, sizeof(void*)*3);
v___y_980_ = v_hashCode_989_;
goto v___jp_979_;
}
case 4:
{
uint64_t v_hashCode_990_; 
v_hashCode_990_ = lean_ctor_get_uint64(v_lhs_968_, sizeof(void*)*3);
v___y_980_ = v_hashCode_990_;
goto v___jp_979_;
}
case 5:
{
uint64_t v_hashCode_991_; 
v_hashCode_991_ = lean_ctor_get_uint64(v_lhs_968_, sizeof(void*)*5);
v___y_980_ = v_hashCode_991_;
goto v___jp_979_;
}
default: 
{
uint64_t v_hashCode_992_; 
v_hashCode_992_ = lean_ctor_get_uint64(v_lhs_968_, sizeof(void*)*4);
v___y_980_ = v_hashCode_992_;
goto v___jp_979_;
}
}
v___jp_972_:
{
uint64_t v___x_975_; uint64_t v___x_976_; uint64_t v___x_977_; lean_object* v___x_978_; 
v___x_975_ = lean_uint64_mix_hash(v___y_973_, v___y_974_);
v___x_976_ = lean_uint64_mix_hash(v___x_971_, v___x_975_);
v___x_977_ = lean_uint64_mix_hash(v___x_970_, v___x_976_);
v___x_978_ = lean_alloc_ctor(5, 5, 8);
lean_ctor_set(v___x_978_, 0, v_l_965_);
lean_ctor_set(v___x_978_, 1, v_r_966_);
lean_ctor_set(v___x_978_, 2, v_w_967_);
lean_ctor_set(v___x_978_, 3, v_lhs_968_);
lean_ctor_set(v___x_978_, 4, v_rhs_969_);
lean_ctor_set_uint64(v___x_978_, sizeof(void*)*5, v___x_977_);
return v___x_978_;
}
v___jp_979_:
{
switch(lean_obj_tag(v_rhs_969_))
{
case 0:
{
uint64_t v_hashCode_981_; 
v_hashCode_981_ = lean_ctor_get_uint64(v_rhs_969_, sizeof(void*)*2);
v___y_973_ = v___y_980_;
v___y_974_ = v_hashCode_981_;
goto v___jp_972_;
}
case 1:
{
uint64_t v_hashCode_982_; 
v_hashCode_982_ = lean_ctor_get_uint64(v_rhs_969_, sizeof(void*)*2);
v___y_973_ = v___y_980_;
v___y_974_ = v_hashCode_982_;
goto v___jp_972_;
}
case 3:
{
uint64_t v_hashCode_983_; 
v_hashCode_983_ = lean_ctor_get_uint64(v_rhs_969_, sizeof(void*)*3);
v___y_973_ = v___y_980_;
v___y_974_ = v_hashCode_983_;
goto v___jp_972_;
}
case 4:
{
uint64_t v_hashCode_984_; 
v_hashCode_984_ = lean_ctor_get_uint64(v_rhs_969_, sizeof(void*)*3);
v___y_973_ = v___y_980_;
v___y_974_ = v_hashCode_984_;
goto v___jp_972_;
}
case 5:
{
uint64_t v_hashCode_985_; 
v_hashCode_985_ = lean_ctor_get_uint64(v_rhs_969_, sizeof(void*)*5);
v___y_973_ = v___y_980_;
v___y_974_ = v_hashCode_985_;
goto v___jp_972_;
}
default: 
{
uint64_t v_hashCode_986_; 
v_hashCode_986_ = lean_ctor_get_uint64(v_rhs_969_, sizeof(void*)*4);
v___y_973_ = v___y_980_;
v___y_974_ = v_hashCode_986_;
goto v___jp_972_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append___override(lean_object* v_l_993_, lean_object* v_r_994_, lean_object* v_w_995_, lean_object* v_lhs_996_, lean_object* v_rhs_997_, lean_object* v_h_998_){
_start:
{
lean_object* v___x_999_; 
v___x_999_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_993_, v_r_994_, v_w_995_, v_lhs_996_, v_rhs_997_);
return v___x_999_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(lean_object* v_w_1000_, lean_object* v_w_x27_1001_, lean_object* v_n_1002_, lean_object* v_expr_1003_){
_start:
{
uint64_t v___x_1004_; uint64_t v___x_1005_; uint64_t v___x_1006_; uint64_t v___y_1008_; 
v___x_1004_ = 23ULL;
v___x_1005_ = lean_uint64_of_nat(v_w_x27_1001_);
v___x_1006_ = lean_uint64_of_nat(v_n_1002_);
switch(lean_obj_tag(v_expr_1003_))
{
case 0:
{
uint64_t v_hashCode_1013_; 
v_hashCode_1013_ = lean_ctor_get_uint64(v_expr_1003_, sizeof(void*)*2);
v___y_1008_ = v_hashCode_1013_;
goto v___jp_1007_;
}
case 1:
{
uint64_t v_hashCode_1014_; 
v_hashCode_1014_ = lean_ctor_get_uint64(v_expr_1003_, sizeof(void*)*2);
v___y_1008_ = v_hashCode_1014_;
goto v___jp_1007_;
}
case 3:
{
uint64_t v_hashCode_1015_; 
v_hashCode_1015_ = lean_ctor_get_uint64(v_expr_1003_, sizeof(void*)*3);
v___y_1008_ = v_hashCode_1015_;
goto v___jp_1007_;
}
case 4:
{
uint64_t v_hashCode_1016_; 
v_hashCode_1016_ = lean_ctor_get_uint64(v_expr_1003_, sizeof(void*)*3);
v___y_1008_ = v_hashCode_1016_;
goto v___jp_1007_;
}
case 5:
{
uint64_t v_hashCode_1017_; 
v_hashCode_1017_ = lean_ctor_get_uint64(v_expr_1003_, sizeof(void*)*5);
v___y_1008_ = v_hashCode_1017_;
goto v___jp_1007_;
}
default: 
{
uint64_t v_hashCode_1018_; 
v_hashCode_1018_ = lean_ctor_get_uint64(v_expr_1003_, sizeof(void*)*4);
v___y_1008_ = v_hashCode_1018_;
goto v___jp_1007_;
}
}
v___jp_1007_:
{
uint64_t v___x_1009_; uint64_t v___x_1010_; uint64_t v___x_1011_; lean_object* v___x_1012_; 
v___x_1009_ = lean_uint64_mix_hash(v___x_1006_, v___y_1008_);
v___x_1010_ = lean_uint64_mix_hash(v___x_1005_, v___x_1009_);
v___x_1011_ = lean_uint64_mix_hash(v___x_1004_, v___x_1010_);
v___x_1012_ = lean_alloc_ctor(6, 4, 8);
lean_ctor_set(v___x_1012_, 0, v_w_1000_);
lean_ctor_set(v___x_1012_, 1, v_w_x27_1001_);
lean_ctor_set(v___x_1012_, 2, v_n_1002_);
lean_ctor_set(v___x_1012_, 3, v_expr_1003_);
lean_ctor_set_uint64(v___x_1012_, sizeof(void*)*4, v___x_1011_);
return v___x_1012_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate___override(lean_object* v_w_1019_, lean_object* v_w_x27_1020_, lean_object* v_n_1021_, lean_object* v_expr_1022_, lean_object* v_h_1023_){
_start:
{
lean_object* v___x_1024_; 
v___x_1024_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_1019_, v_w_x27_1020_, v_n_1021_, v_expr_1022_);
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(lean_object* v_m_1025_, lean_object* v_n_1026_, lean_object* v_lhs_1027_, lean_object* v_rhs_1028_){
_start:
{
uint64_t v___x_1029_; uint64_t v___x_1030_; uint64_t v___y_1032_; uint64_t v___y_1033_; uint64_t v___y_1039_; 
v___x_1029_ = 29ULL;
v___x_1030_ = lean_uint64_of_nat(v_m_1025_);
switch(lean_obj_tag(v_lhs_1027_))
{
case 0:
{
uint64_t v_hashCode_1046_; 
v_hashCode_1046_ = lean_ctor_get_uint64(v_lhs_1027_, sizeof(void*)*2);
v___y_1039_ = v_hashCode_1046_;
goto v___jp_1038_;
}
case 1:
{
uint64_t v_hashCode_1047_; 
v_hashCode_1047_ = lean_ctor_get_uint64(v_lhs_1027_, sizeof(void*)*2);
v___y_1039_ = v_hashCode_1047_;
goto v___jp_1038_;
}
case 3:
{
uint64_t v_hashCode_1048_; 
v_hashCode_1048_ = lean_ctor_get_uint64(v_lhs_1027_, sizeof(void*)*3);
v___y_1039_ = v_hashCode_1048_;
goto v___jp_1038_;
}
case 4:
{
uint64_t v_hashCode_1049_; 
v_hashCode_1049_ = lean_ctor_get_uint64(v_lhs_1027_, sizeof(void*)*3);
v___y_1039_ = v_hashCode_1049_;
goto v___jp_1038_;
}
case 5:
{
uint64_t v_hashCode_1050_; 
v_hashCode_1050_ = lean_ctor_get_uint64(v_lhs_1027_, sizeof(void*)*5);
v___y_1039_ = v_hashCode_1050_;
goto v___jp_1038_;
}
default: 
{
uint64_t v_hashCode_1051_; 
v_hashCode_1051_ = lean_ctor_get_uint64(v_lhs_1027_, sizeof(void*)*4);
v___y_1039_ = v_hashCode_1051_;
goto v___jp_1038_;
}
}
v___jp_1031_:
{
uint64_t v___x_1034_; uint64_t v___x_1035_; uint64_t v___x_1036_; lean_object* v___x_1037_; 
v___x_1034_ = lean_uint64_mix_hash(v___y_1032_, v___y_1033_);
v___x_1035_ = lean_uint64_mix_hash(v___x_1030_, v___x_1034_);
v___x_1036_ = lean_uint64_mix_hash(v___x_1029_, v___x_1035_);
v___x_1037_ = lean_alloc_ctor(7, 4, 8);
lean_ctor_set(v___x_1037_, 0, v_m_1025_);
lean_ctor_set(v___x_1037_, 1, v_n_1026_);
lean_ctor_set(v___x_1037_, 2, v_lhs_1027_);
lean_ctor_set(v___x_1037_, 3, v_rhs_1028_);
lean_ctor_set_uint64(v___x_1037_, sizeof(void*)*4, v___x_1036_);
return v___x_1037_;
}
v___jp_1038_:
{
switch(lean_obj_tag(v_rhs_1028_))
{
case 0:
{
uint64_t v_hashCode_1040_; 
v_hashCode_1040_ = lean_ctor_get_uint64(v_rhs_1028_, sizeof(void*)*2);
v___y_1032_ = v___y_1039_;
v___y_1033_ = v_hashCode_1040_;
goto v___jp_1031_;
}
case 1:
{
uint64_t v_hashCode_1041_; 
v_hashCode_1041_ = lean_ctor_get_uint64(v_rhs_1028_, sizeof(void*)*2);
v___y_1032_ = v___y_1039_;
v___y_1033_ = v_hashCode_1041_;
goto v___jp_1031_;
}
case 3:
{
uint64_t v_hashCode_1042_; 
v_hashCode_1042_ = lean_ctor_get_uint64(v_rhs_1028_, sizeof(void*)*3);
v___y_1032_ = v___y_1039_;
v___y_1033_ = v_hashCode_1042_;
goto v___jp_1031_;
}
case 4:
{
uint64_t v_hashCode_1043_; 
v_hashCode_1043_ = lean_ctor_get_uint64(v_rhs_1028_, sizeof(void*)*3);
v___y_1032_ = v___y_1039_;
v___y_1033_ = v_hashCode_1043_;
goto v___jp_1031_;
}
case 5:
{
uint64_t v_hashCode_1044_; 
v_hashCode_1044_ = lean_ctor_get_uint64(v_rhs_1028_, sizeof(void*)*5);
v___y_1032_ = v___y_1039_;
v___y_1033_ = v_hashCode_1044_;
goto v___jp_1031_;
}
default: 
{
uint64_t v_hashCode_1045_; 
v_hashCode_1045_ = lean_ctor_get_uint64(v_rhs_1028_, sizeof(void*)*4);
v___y_1032_ = v___y_1039_;
v___y_1033_ = v_hashCode_1045_;
goto v___jp_1031_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(lean_object* v_m_1052_, lean_object* v_n_1053_, lean_object* v_lhs_1054_, lean_object* v_rhs_1055_){
_start:
{
uint64_t v___x_1056_; uint64_t v___x_1057_; uint64_t v___y_1059_; uint64_t v___y_1060_; uint64_t v___y_1066_; 
v___x_1056_ = 31ULL;
v___x_1057_ = lean_uint64_of_nat(v_m_1052_);
switch(lean_obj_tag(v_lhs_1054_))
{
case 0:
{
uint64_t v_hashCode_1073_; 
v_hashCode_1073_ = lean_ctor_get_uint64(v_lhs_1054_, sizeof(void*)*2);
v___y_1066_ = v_hashCode_1073_;
goto v___jp_1065_;
}
case 1:
{
uint64_t v_hashCode_1074_; 
v_hashCode_1074_ = lean_ctor_get_uint64(v_lhs_1054_, sizeof(void*)*2);
v___y_1066_ = v_hashCode_1074_;
goto v___jp_1065_;
}
case 3:
{
uint64_t v_hashCode_1075_; 
v_hashCode_1075_ = lean_ctor_get_uint64(v_lhs_1054_, sizeof(void*)*3);
v___y_1066_ = v_hashCode_1075_;
goto v___jp_1065_;
}
case 4:
{
uint64_t v_hashCode_1076_; 
v_hashCode_1076_ = lean_ctor_get_uint64(v_lhs_1054_, sizeof(void*)*3);
v___y_1066_ = v_hashCode_1076_;
goto v___jp_1065_;
}
case 5:
{
uint64_t v_hashCode_1077_; 
v_hashCode_1077_ = lean_ctor_get_uint64(v_lhs_1054_, sizeof(void*)*5);
v___y_1066_ = v_hashCode_1077_;
goto v___jp_1065_;
}
default: 
{
uint64_t v_hashCode_1078_; 
v_hashCode_1078_ = lean_ctor_get_uint64(v_lhs_1054_, sizeof(void*)*4);
v___y_1066_ = v_hashCode_1078_;
goto v___jp_1065_;
}
}
v___jp_1058_:
{
uint64_t v___x_1061_; uint64_t v___x_1062_; uint64_t v___x_1063_; lean_object* v___x_1064_; 
v___x_1061_ = lean_uint64_mix_hash(v___y_1059_, v___y_1060_);
v___x_1062_ = lean_uint64_mix_hash(v___x_1057_, v___x_1061_);
v___x_1063_ = lean_uint64_mix_hash(v___x_1056_, v___x_1062_);
v___x_1064_ = lean_alloc_ctor(8, 4, 8);
lean_ctor_set(v___x_1064_, 0, v_m_1052_);
lean_ctor_set(v___x_1064_, 1, v_n_1053_);
lean_ctor_set(v___x_1064_, 2, v_lhs_1054_);
lean_ctor_set(v___x_1064_, 3, v_rhs_1055_);
lean_ctor_set_uint64(v___x_1064_, sizeof(void*)*4, v___x_1063_);
return v___x_1064_;
}
v___jp_1065_:
{
switch(lean_obj_tag(v_rhs_1055_))
{
case 0:
{
uint64_t v_hashCode_1067_; 
v_hashCode_1067_ = lean_ctor_get_uint64(v_rhs_1055_, sizeof(void*)*2);
v___y_1059_ = v___y_1066_;
v___y_1060_ = v_hashCode_1067_;
goto v___jp_1058_;
}
case 1:
{
uint64_t v_hashCode_1068_; 
v_hashCode_1068_ = lean_ctor_get_uint64(v_rhs_1055_, sizeof(void*)*2);
v___y_1059_ = v___y_1066_;
v___y_1060_ = v_hashCode_1068_;
goto v___jp_1058_;
}
case 3:
{
uint64_t v_hashCode_1069_; 
v_hashCode_1069_ = lean_ctor_get_uint64(v_rhs_1055_, sizeof(void*)*3);
v___y_1059_ = v___y_1066_;
v___y_1060_ = v_hashCode_1069_;
goto v___jp_1058_;
}
case 4:
{
uint64_t v_hashCode_1070_; 
v_hashCode_1070_ = lean_ctor_get_uint64(v_rhs_1055_, sizeof(void*)*3);
v___y_1059_ = v___y_1066_;
v___y_1060_ = v_hashCode_1070_;
goto v___jp_1058_;
}
case 5:
{
uint64_t v_hashCode_1071_; 
v_hashCode_1071_ = lean_ctor_get_uint64(v_rhs_1055_, sizeof(void*)*5);
v___y_1059_ = v___y_1066_;
v___y_1060_ = v_hashCode_1071_;
goto v___jp_1058_;
}
default: 
{
uint64_t v_hashCode_1072_; 
v_hashCode_1072_ = lean_ctor_get_uint64(v_rhs_1055_, sizeof(void*)*4);
v___y_1059_ = v___y_1066_;
v___y_1060_ = v_hashCode_1072_;
goto v___jp_1058_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(lean_object* v_m_1079_, lean_object* v_n_1080_, lean_object* v_lhs_1081_, lean_object* v_rhs_1082_){
_start:
{
uint64_t v___x_1083_; uint64_t v___x_1084_; uint64_t v___y_1086_; uint64_t v___y_1087_; uint64_t v___y_1093_; 
v___x_1083_ = 37ULL;
v___x_1084_ = lean_uint64_of_nat(v_m_1079_);
switch(lean_obj_tag(v_lhs_1081_))
{
case 0:
{
uint64_t v_hashCode_1100_; 
v_hashCode_1100_ = lean_ctor_get_uint64(v_lhs_1081_, sizeof(void*)*2);
v___y_1093_ = v_hashCode_1100_;
goto v___jp_1092_;
}
case 1:
{
uint64_t v_hashCode_1101_; 
v_hashCode_1101_ = lean_ctor_get_uint64(v_lhs_1081_, sizeof(void*)*2);
v___y_1093_ = v_hashCode_1101_;
goto v___jp_1092_;
}
case 3:
{
uint64_t v_hashCode_1102_; 
v_hashCode_1102_ = lean_ctor_get_uint64(v_lhs_1081_, sizeof(void*)*3);
v___y_1093_ = v_hashCode_1102_;
goto v___jp_1092_;
}
case 4:
{
uint64_t v_hashCode_1103_; 
v_hashCode_1103_ = lean_ctor_get_uint64(v_lhs_1081_, sizeof(void*)*3);
v___y_1093_ = v_hashCode_1103_;
goto v___jp_1092_;
}
case 5:
{
uint64_t v_hashCode_1104_; 
v_hashCode_1104_ = lean_ctor_get_uint64(v_lhs_1081_, sizeof(void*)*5);
v___y_1093_ = v_hashCode_1104_;
goto v___jp_1092_;
}
default: 
{
uint64_t v_hashCode_1105_; 
v_hashCode_1105_ = lean_ctor_get_uint64(v_lhs_1081_, sizeof(void*)*4);
v___y_1093_ = v_hashCode_1105_;
goto v___jp_1092_;
}
}
v___jp_1085_:
{
uint64_t v___x_1088_; uint64_t v___x_1089_; uint64_t v___x_1090_; lean_object* v___x_1091_; 
v___x_1088_ = lean_uint64_mix_hash(v___y_1086_, v___y_1087_);
v___x_1089_ = lean_uint64_mix_hash(v___x_1084_, v___x_1088_);
v___x_1090_ = lean_uint64_mix_hash(v___x_1083_, v___x_1089_);
v___x_1091_ = lean_alloc_ctor(9, 4, 8);
lean_ctor_set(v___x_1091_, 0, v_m_1079_);
lean_ctor_set(v___x_1091_, 1, v_n_1080_);
lean_ctor_set(v___x_1091_, 2, v_lhs_1081_);
lean_ctor_set(v___x_1091_, 3, v_rhs_1082_);
lean_ctor_set_uint64(v___x_1091_, sizeof(void*)*4, v___x_1090_);
return v___x_1091_;
}
v___jp_1092_:
{
switch(lean_obj_tag(v_rhs_1082_))
{
case 0:
{
uint64_t v_hashCode_1094_; 
v_hashCode_1094_ = lean_ctor_get_uint64(v_rhs_1082_, sizeof(void*)*2);
v___y_1086_ = v___y_1093_;
v___y_1087_ = v_hashCode_1094_;
goto v___jp_1085_;
}
case 1:
{
uint64_t v_hashCode_1095_; 
v_hashCode_1095_ = lean_ctor_get_uint64(v_rhs_1082_, sizeof(void*)*2);
v___y_1086_ = v___y_1093_;
v___y_1087_ = v_hashCode_1095_;
goto v___jp_1085_;
}
case 3:
{
uint64_t v_hashCode_1096_; 
v_hashCode_1096_ = lean_ctor_get_uint64(v_rhs_1082_, sizeof(void*)*3);
v___y_1086_ = v___y_1093_;
v___y_1087_ = v_hashCode_1096_;
goto v___jp_1085_;
}
case 4:
{
uint64_t v_hashCode_1097_; 
v_hashCode_1097_ = lean_ctor_get_uint64(v_rhs_1082_, sizeof(void*)*3);
v___y_1086_ = v___y_1093_;
v___y_1087_ = v_hashCode_1097_;
goto v___jp_1085_;
}
case 5:
{
uint64_t v_hashCode_1098_; 
v_hashCode_1098_ = lean_ctor_get_uint64(v_rhs_1082_, sizeof(void*)*5);
v___y_1086_ = v___y_1093_;
v___y_1087_ = v_hashCode_1098_;
goto v___jp_1085_;
}
default: 
{
uint64_t v_hashCode_1099_; 
v_hashCode_1099_ = lean_ctor_get_uint64(v_rhs_1082_, sizeof(void*)*4);
v___y_1086_ = v___y_1093_;
v___y_1087_ = v_hashCode_1099_;
goto v___jp_1085_;
}
}
}
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVExpr_hashCode___override___redArg(lean_object* v_x_1106_){
_start:
{
switch(lean_obj_tag(v_x_1106_))
{
case 0:
{
uint64_t v_hashCode_1107_; 
v_hashCode_1107_ = lean_ctor_get_uint64(v_x_1106_, sizeof(void*)*2);
return v_hashCode_1107_;
}
case 1:
{
uint64_t v_hashCode_1108_; 
v_hashCode_1108_ = lean_ctor_get_uint64(v_x_1106_, sizeof(void*)*2);
return v_hashCode_1108_;
}
case 3:
{
uint64_t v_hashCode_1109_; 
v_hashCode_1109_ = lean_ctor_get_uint64(v_x_1106_, sizeof(void*)*3);
return v_hashCode_1109_;
}
case 4:
{
uint64_t v_hashCode_1110_; 
v_hashCode_1110_ = lean_ctor_get_uint64(v_x_1106_, sizeof(void*)*3);
return v_hashCode_1110_;
}
case 5:
{
uint64_t v_hashCode_1111_; 
v_hashCode_1111_ = lean_ctor_get_uint64(v_x_1106_, sizeof(void*)*5);
return v_hashCode_1111_;
}
default: 
{
uint64_t v_hashCode_1112_; 
v_hashCode_1112_ = lean_ctor_get_uint64(v_x_1106_, sizeof(void*)*4);
return v_hashCode_1112_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_hashCode___override___redArg___boxed(lean_object* v_x_1113_){
_start:
{
uint64_t v_res_1114_; lean_object* v_r_1115_; 
v_res_1114_ = l_Std_Tactic_BVDecide_BVExpr_hashCode___override___redArg(v_x_1113_);
lean_dec_ref(v_x_1113_);
v_r_1115_ = lean_box_uint64(v_res_1114_);
return v_r_1115_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVExpr_hashCode___override(lean_object* v_a_1116_, lean_object* v_x_1117_){
_start:
{
switch(lean_obj_tag(v_x_1117_))
{
case 0:
{
uint64_t v_hashCode_1118_; 
v_hashCode_1118_ = lean_ctor_get_uint64(v_x_1117_, sizeof(void*)*2);
return v_hashCode_1118_;
}
case 1:
{
uint64_t v_hashCode_1119_; 
v_hashCode_1119_ = lean_ctor_get_uint64(v_x_1117_, sizeof(void*)*2);
return v_hashCode_1119_;
}
case 3:
{
uint64_t v_hashCode_1120_; 
v_hashCode_1120_ = lean_ctor_get_uint64(v_x_1117_, sizeof(void*)*3);
return v_hashCode_1120_;
}
case 4:
{
uint64_t v_hashCode_1121_; 
v_hashCode_1121_ = lean_ctor_get_uint64(v_x_1117_, sizeof(void*)*3);
return v_hashCode_1121_;
}
case 5:
{
uint64_t v_hashCode_1122_; 
v_hashCode_1122_ = lean_ctor_get_uint64(v_x_1117_, sizeof(void*)*5);
return v_hashCode_1122_;
}
default: 
{
uint64_t v_hashCode_1123_; 
v_hashCode_1123_ = lean_ctor_get_uint64(v_x_1117_, sizeof(void*)*4);
return v_hashCode_1123_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_hashCode___override___boxed(lean_object* v_a_1124_, lean_object* v_x_1125_){
_start:
{
uint64_t v_res_1126_; lean_object* v_r_1127_; 
v_res_1126_ = l_Std_Tactic_BVDecide_BVExpr_hashCode___override(v_a_1124_, v_x_1125_);
lean_dec_ref(v_x_1125_);
lean_dec(v_a_1124_);
v_r_1127_ = lean_box_uint64(v_res_1126_);
return v_r_1127_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___lam__0(lean_object* v_expr_1128_){
_start:
{
switch(lean_obj_tag(v_expr_1128_))
{
case 0:
{
uint64_t v_hashCode_1129_; 
v_hashCode_1129_ = lean_ctor_get_uint64(v_expr_1128_, sizeof(void*)*2);
return v_hashCode_1129_;
}
case 1:
{
uint64_t v_hashCode_1130_; 
v_hashCode_1130_ = lean_ctor_get_uint64(v_expr_1128_, sizeof(void*)*2);
return v_hashCode_1130_;
}
case 3:
{
uint64_t v_hashCode_1131_; 
v_hashCode_1131_ = lean_ctor_get_uint64(v_expr_1128_, sizeof(void*)*3);
return v_hashCode_1131_;
}
case 4:
{
uint64_t v_hashCode_1132_; 
v_hashCode_1132_ = lean_ctor_get_uint64(v_expr_1128_, sizeof(void*)*3);
return v_hashCode_1132_;
}
case 5:
{
uint64_t v_hashCode_1133_; 
v_hashCode_1133_ = lean_ctor_get_uint64(v_expr_1128_, sizeof(void*)*5);
return v_hashCode_1133_;
}
default: 
{
uint64_t v_hashCode_1134_; 
v_hashCode_1134_ = lean_ctor_get_uint64(v_expr_1128_, sizeof(void*)*4);
return v_hashCode_1134_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___lam__0___boxed(lean_object* v_expr_1135_){
_start:
{
uint64_t v_res_1136_; lean_object* v_r_1137_; 
v_res_1136_ = l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___lam__0(v_expr_1135_);
lean_dec_ref(v_expr_1135_);
v_r_1137_ = lean_box_uint64(v_res_1136_);
return v_r_1137_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg(){
_start:
{
lean_object* v___f_1140_; 
v___f_1140_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___closed__0));
return v___f_1140_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___boxed(lean_object* v___dummy_1141_){
_start:
{
lean_object* v_res_1142_; 
v_res_1142_ = l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg();
return v_res_1142_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable(lean_object* v_w_1143_){
_start:
{
lean_object* v___f_1144_; 
v___f_1144_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___closed__0));
return v___f_1144_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable___boxed(lean_object* v_w_1145_){
_start:
{
lean_object* v_res_1146_; 
v_res_1146_ = l_Std_Tactic_BVDecide_BVExpr_instHashable(v_w_1145_);
lean_dec(v_w_1145_);
return v_res_1146_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe___redArg(lean_object* v_a_1147_, lean_object* v_b_1148_, lean_object* v_k_1149_){
_start:
{
size_t v___x_1150_; size_t v___x_1151_; uint8_t v___x_1152_; 
v___x_1150_ = lean_ptr_addr(v_a_1147_);
v___x_1151_ = lean_ptr_addr(v_b_1148_);
v___x_1152_ = lean_usize_dec_eq(v___x_1150_, v___x_1151_);
if (v___x_1152_ == 0)
{
lean_object* v___x_1153_; lean_object* v___x_1154_; uint8_t v___x_1155_; 
v___x_1153_ = lean_box(0);
v___x_1154_ = lean_apply_1(v_k_1149_, v___x_1153_);
v___x_1155_ = lean_unbox(v___x_1154_);
return v___x_1155_;
}
else
{
lean_dec_ref(v_k_1149_);
return v___x_1152_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe___redArg___boxed(lean_object* v_a_1156_, lean_object* v_b_1157_, lean_object* v_k_1158_){
_start:
{
uint8_t v_res_1159_; lean_object* v_r_1160_; 
v_res_1159_ = l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe___redArg(v_a_1156_, v_b_1157_, v_k_1158_);
lean_dec_ref(v_b_1157_);
lean_dec_ref(v_a_1156_);
v_r_1160_ = lean_box(v_res_1159_);
return v_r_1160_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe(lean_object* v_w_1161_, lean_object* v_a_1162_, lean_object* v_b_1163_, lean_object* v_k_1164_, lean_object* v_h_1165_){
_start:
{
size_t v___x_1166_; size_t v___x_1167_; uint8_t v___x_1168_; 
v___x_1166_ = lean_ptr_addr(v_a_1162_);
v___x_1167_ = lean_ptr_addr(v_b_1163_);
v___x_1168_ = lean_usize_dec_eq(v___x_1166_, v___x_1167_);
if (v___x_1168_ == 0)
{
lean_object* v___x_1169_; lean_object* v___x_1170_; uint8_t v___x_1171_; 
v___x_1169_ = lean_box(0);
v___x_1170_ = lean_apply_1(v_k_1164_, v___x_1169_);
v___x_1171_ = lean_unbox(v___x_1170_);
return v___x_1171_;
}
else
{
lean_dec_ref(v_k_1164_);
return v___x_1168_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe___boxed(lean_object* v_w_1172_, lean_object* v_a_1173_, lean_object* v_b_1174_, lean_object* v_k_1175_, lean_object* v_h_1176_){
_start:
{
uint8_t v_res_1177_; lean_object* v_r_1178_; 
v_res_1177_ = l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe(v_w_1172_, v_a_1173_, v_b_1174_, v_k_1175_, v_h_1176_);
lean_dec_ref(v_b_1174_);
lean_dec_ref(v_a_1173_);
lean_dec(v_w_1172_);
v_r_1178_ = lean_box(v_res_1177_);
return v_r_1178_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(lean_object* v_l_1179_, lean_object* v_r_1180_){
_start:
{
size_t v___x_1181_; size_t v___x_1182_; uint8_t v___x_1183_; uint64_t v___y_1185_; uint64_t v___y_1186_; uint64_t v___y_1271_; 
v___x_1181_ = lean_ptr_addr(v_l_1179_);
v___x_1182_ = lean_ptr_addr(v_r_1180_);
v___x_1183_ = lean_usize_dec_eq(v___x_1181_, v___x_1182_);
if (v___x_1183_ == 0)
{
switch(lean_obj_tag(v_l_1179_))
{
case 0:
{
uint64_t v_hashCode_1278_; 
v_hashCode_1278_ = lean_ctor_get_uint64(v_l_1179_, sizeof(void*)*2);
v___y_1271_ = v_hashCode_1278_;
goto v___jp_1270_;
}
case 1:
{
uint64_t v_hashCode_1279_; 
v_hashCode_1279_ = lean_ctor_get_uint64(v_l_1179_, sizeof(void*)*2);
v___y_1271_ = v_hashCode_1279_;
goto v___jp_1270_;
}
case 3:
{
uint64_t v_hashCode_1280_; 
v_hashCode_1280_ = lean_ctor_get_uint64(v_l_1179_, sizeof(void*)*3);
v___y_1271_ = v_hashCode_1280_;
goto v___jp_1270_;
}
case 4:
{
uint64_t v_hashCode_1281_; 
v_hashCode_1281_ = lean_ctor_get_uint64(v_l_1179_, sizeof(void*)*3);
v___y_1271_ = v_hashCode_1281_;
goto v___jp_1270_;
}
case 5:
{
uint64_t v_hashCode_1282_; 
v_hashCode_1282_ = lean_ctor_get_uint64(v_l_1179_, sizeof(void*)*5);
v___y_1271_ = v_hashCode_1282_;
goto v___jp_1270_;
}
default: 
{
uint64_t v_hashCode_1283_; 
v_hashCode_1283_ = lean_ctor_get_uint64(v_l_1179_, sizeof(void*)*4);
v___y_1271_ = v_hashCode_1283_;
goto v___jp_1270_;
}
}
}
else
{
return v___x_1183_;
}
v___jp_1184_:
{
uint8_t v___x_1187_; 
v___x_1187_ = lean_uint64_dec_eq(v___y_1185_, v___y_1186_);
if (v___x_1187_ == 0)
{
return v___x_1183_;
}
else
{
switch(lean_obj_tag(v_l_1179_))
{
case 0:
{
if (lean_obj_tag(v_r_1180_) == 0)
{
lean_object* v_idx_1188_; lean_object* v_idx_1189_; uint8_t v___x_1190_; 
v_idx_1188_ = lean_ctor_get(v_l_1179_, 1);
v_idx_1189_ = lean_ctor_get(v_r_1180_, 1);
v___x_1190_ = lean_nat_dec_eq(v_idx_1188_, v_idx_1189_);
return v___x_1190_;
}
else
{
return v___x_1183_;
}
}
case 1:
{
if (lean_obj_tag(v_r_1180_) == 1)
{
lean_object* v_val_1191_; lean_object* v_val_1192_; uint8_t v___x_1193_; 
v_val_1191_ = lean_ctor_get(v_l_1179_, 1);
v_val_1192_ = lean_ctor_get(v_r_1180_, 1);
v___x_1193_ = lean_nat_dec_eq(v_val_1191_, v_val_1192_);
return v___x_1193_;
}
else
{
return v___x_1183_;
}
}
case 2:
{
if (lean_obj_tag(v_r_1180_) == 2)
{
lean_object* v_w_1194_; lean_object* v_start_1195_; lean_object* v_expr_1196_; lean_object* v_w_1197_; lean_object* v_start_1198_; lean_object* v_expr_1199_; uint8_t v___x_1200_; 
v_w_1194_ = lean_ctor_get(v_l_1179_, 0);
v_start_1195_ = lean_ctor_get(v_l_1179_, 1);
v_expr_1196_ = lean_ctor_get(v_l_1179_, 3);
v_w_1197_ = lean_ctor_get(v_r_1180_, 0);
v_start_1198_ = lean_ctor_get(v_r_1180_, 1);
v_expr_1199_ = lean_ctor_get(v_r_1180_, 3);
v___x_1200_ = lean_nat_dec_eq(v_w_1194_, v_w_1197_);
if (v___x_1200_ == 0)
{
return v___x_1183_;
}
else
{
uint8_t v___x_1201_; 
v___x_1201_ = lean_nat_dec_eq(v_start_1195_, v_start_1198_);
if (v___x_1201_ == 0)
{
return v___x_1201_;
}
else
{
uint8_t v_decide_1202_; 
v_decide_1202_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_expr_1196_, v_expr_1199_);
if (v_decide_1202_ == 0)
{
return v___x_1183_;
}
else
{
return v___x_1201_;
}
}
}
}
else
{
return v___x_1183_;
}
}
case 3:
{
if (lean_obj_tag(v_r_1180_) == 3)
{
lean_object* v_lhs_1203_; uint8_t v_op_1204_; lean_object* v_rhs_1205_; lean_object* v_lhs_1206_; uint8_t v_op_1207_; lean_object* v_rhs_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; uint8_t v___x_1213_; 
v_lhs_1203_ = lean_ctor_get(v_l_1179_, 1);
v_op_1204_ = lean_ctor_get_uint8(v_l_1179_, sizeof(void*)*3 + 8);
v_rhs_1205_ = lean_ctor_get(v_l_1179_, 2);
v_lhs_1206_ = lean_ctor_get(v_r_1180_, 1);
v_op_1207_ = lean_ctor_get_uint8(v_r_1180_, sizeof(void*)*3 + 8);
v_rhs_1208_ = lean_ctor_get(v_r_1180_, 2);
v___x_1209_ = lean_box(v_op_1204_);
v___x_1210_ = lean_obj_tag_nat(v___x_1209_);
lean_dec(v___x_1209_);
v___x_1211_ = lean_box(v_op_1207_);
v___x_1212_ = lean_obj_tag_nat(v___x_1211_);
lean_dec(v___x_1211_);
v___x_1213_ = lean_nat_dec_eq(v___x_1210_, v___x_1212_);
if (v___x_1213_ == 0)
{
return v___x_1213_;
}
else
{
uint8_t v_decide_1214_; 
v_decide_1214_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_lhs_1203_, v_lhs_1206_);
if (v_decide_1214_ == 0)
{
return v___x_1183_;
}
else
{
uint8_t v_decide_1215_; 
v_decide_1215_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_rhs_1205_, v_rhs_1208_);
if (v_decide_1215_ == 0)
{
return v___x_1183_;
}
else
{
return v___x_1213_;
}
}
}
}
else
{
return v___x_1183_;
}
}
case 4:
{
if (lean_obj_tag(v_r_1180_) == 4)
{
lean_object* v_op_1216_; lean_object* v_operand_1217_; lean_object* v_op_1218_; lean_object* v_operand_1219_; uint8_t v___x_1220_; 
v_op_1216_ = lean_ctor_get(v_l_1179_, 1);
v_operand_1217_ = lean_ctor_get(v_l_1179_, 2);
v_op_1218_ = lean_ctor_get(v_r_1180_, 1);
v_operand_1219_ = lean_ctor_get(v_r_1180_, 2);
v___x_1220_ = l_Std_Tactic_BVDecide_instDecidableEqBVUnOp_decEq(v_op_1216_, v_op_1218_);
if (v___x_1220_ == 0)
{
return v___x_1220_;
}
else
{
uint8_t v_decide_1221_; 
v_decide_1221_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_operand_1217_, v_operand_1219_);
if (v_decide_1221_ == 0)
{
return v___x_1183_;
}
else
{
return v___x_1220_;
}
}
}
else
{
return v___x_1183_;
}
}
case 5:
{
if (lean_obj_tag(v_r_1180_) == 5)
{
lean_object* v_l_1222_; lean_object* v_r_1223_; lean_object* v_lhs_1224_; lean_object* v_rhs_1225_; lean_object* v_l_1226_; lean_object* v_r_1227_; lean_object* v_lhs_1228_; lean_object* v_rhs_1229_; uint8_t v___x_1230_; 
v_l_1222_ = lean_ctor_get(v_l_1179_, 0);
v_r_1223_ = lean_ctor_get(v_l_1179_, 1);
v_lhs_1224_ = lean_ctor_get(v_l_1179_, 3);
v_rhs_1225_ = lean_ctor_get(v_l_1179_, 4);
v_l_1226_ = lean_ctor_get(v_r_1180_, 0);
v_r_1227_ = lean_ctor_get(v_r_1180_, 1);
v_lhs_1228_ = lean_ctor_get(v_r_1180_, 3);
v_rhs_1229_ = lean_ctor_get(v_r_1180_, 4);
v___x_1230_ = lean_nat_dec_eq(v_l_1222_, v_l_1226_);
if (v___x_1230_ == 0)
{
return v___x_1183_;
}
else
{
uint8_t v___x_1231_; 
v___x_1231_ = lean_nat_dec_eq(v_r_1223_, v_r_1227_);
if (v___x_1231_ == 0)
{
return v___x_1231_;
}
else
{
uint8_t v_decide_1232_; 
v_decide_1232_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_lhs_1224_, v_lhs_1228_);
if (v_decide_1232_ == 0)
{
return v___x_1183_;
}
else
{
uint8_t v_decide_1233_; 
v_decide_1233_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_rhs_1225_, v_rhs_1229_);
if (v_decide_1233_ == 0)
{
return v___x_1183_;
}
else
{
return v___x_1231_;
}
}
}
}
}
else
{
return v___x_1183_;
}
}
case 6:
{
if (lean_obj_tag(v_r_1180_) == 6)
{
lean_object* v_w_1234_; lean_object* v_n_1235_; lean_object* v_expr_1236_; lean_object* v_w_1237_; lean_object* v_n_1238_; lean_object* v_expr_1239_; uint8_t v___x_1240_; 
v_w_1234_ = lean_ctor_get(v_l_1179_, 0);
v_n_1235_ = lean_ctor_get(v_l_1179_, 2);
v_expr_1236_ = lean_ctor_get(v_l_1179_, 3);
v_w_1237_ = lean_ctor_get(v_r_1180_, 0);
v_n_1238_ = lean_ctor_get(v_r_1180_, 2);
v_expr_1239_ = lean_ctor_get(v_r_1180_, 3);
v___x_1240_ = lean_nat_dec_eq(v_n_1235_, v_n_1238_);
if (v___x_1240_ == 0)
{
return v___x_1183_;
}
else
{
uint8_t v___x_1241_; 
v___x_1241_ = lean_nat_dec_eq(v_w_1234_, v_w_1237_);
if (v___x_1241_ == 0)
{
return v___x_1241_;
}
else
{
uint8_t v_decide_1242_; 
v_decide_1242_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_expr_1236_, v_expr_1239_);
if (v_decide_1242_ == 0)
{
return v___x_1183_;
}
else
{
return v___x_1241_;
}
}
}
}
else
{
return v___x_1183_;
}
}
case 7:
{
if (lean_obj_tag(v_r_1180_) == 7)
{
lean_object* v_n_1243_; lean_object* v_lhs_1244_; lean_object* v_rhs_1245_; lean_object* v_n_1246_; lean_object* v_lhs_1247_; lean_object* v_rhs_1248_; uint8_t v___x_1249_; 
v_n_1243_ = lean_ctor_get(v_l_1179_, 1);
v_lhs_1244_ = lean_ctor_get(v_l_1179_, 2);
v_rhs_1245_ = lean_ctor_get(v_l_1179_, 3);
v_n_1246_ = lean_ctor_get(v_r_1180_, 1);
v_lhs_1247_ = lean_ctor_get(v_r_1180_, 2);
v_rhs_1248_ = lean_ctor_get(v_r_1180_, 3);
v___x_1249_ = lean_nat_dec_eq(v_n_1243_, v_n_1246_);
if (v___x_1249_ == 0)
{
return v___x_1249_;
}
else
{
uint8_t v_decide_1250_; 
v_decide_1250_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_lhs_1244_, v_lhs_1247_);
if (v_decide_1250_ == 0)
{
return v___x_1183_;
}
else
{
uint8_t v_decide_1251_; 
v_decide_1251_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_rhs_1245_, v_rhs_1248_);
if (v_decide_1251_ == 0)
{
return v___x_1183_;
}
else
{
return v___x_1249_;
}
}
}
}
else
{
return v___x_1183_;
}
}
case 8:
{
if (lean_obj_tag(v_r_1180_) == 8)
{
lean_object* v_n_1252_; lean_object* v_lhs_1253_; lean_object* v_rhs_1254_; lean_object* v_n_1255_; lean_object* v_lhs_1256_; lean_object* v_rhs_1257_; uint8_t v___x_1258_; 
v_n_1252_ = lean_ctor_get(v_l_1179_, 1);
v_lhs_1253_ = lean_ctor_get(v_l_1179_, 2);
v_rhs_1254_ = lean_ctor_get(v_l_1179_, 3);
v_n_1255_ = lean_ctor_get(v_r_1180_, 1);
v_lhs_1256_ = lean_ctor_get(v_r_1180_, 2);
v_rhs_1257_ = lean_ctor_get(v_r_1180_, 3);
v___x_1258_ = lean_nat_dec_eq(v_n_1252_, v_n_1255_);
if (v___x_1258_ == 0)
{
return v___x_1258_;
}
else
{
uint8_t v_decide_1259_; 
v_decide_1259_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_lhs_1253_, v_lhs_1256_);
if (v_decide_1259_ == 0)
{
return v___x_1183_;
}
else
{
uint8_t v_decide_1260_; 
v_decide_1260_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_rhs_1254_, v_rhs_1257_);
if (v_decide_1260_ == 0)
{
return v___x_1183_;
}
else
{
return v___x_1258_;
}
}
}
}
else
{
return v___x_1183_;
}
}
default: 
{
if (lean_obj_tag(v_r_1180_) == 9)
{
lean_object* v_n_1261_; lean_object* v_lhs_1262_; lean_object* v_rhs_1263_; lean_object* v_n_1264_; lean_object* v_lhs_1265_; lean_object* v_rhs_1266_; uint8_t v___x_1267_; 
v_n_1261_ = lean_ctor_get(v_l_1179_, 1);
v_lhs_1262_ = lean_ctor_get(v_l_1179_, 2);
v_rhs_1263_ = lean_ctor_get(v_l_1179_, 3);
v_n_1264_ = lean_ctor_get(v_r_1180_, 1);
v_lhs_1265_ = lean_ctor_get(v_r_1180_, 2);
v_rhs_1266_ = lean_ctor_get(v_r_1180_, 3);
v___x_1267_ = lean_nat_dec_eq(v_n_1261_, v_n_1264_);
if (v___x_1267_ == 0)
{
return v___x_1267_;
}
else
{
uint8_t v_decide_1268_; 
v_decide_1268_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_lhs_1262_, v_lhs_1265_);
if (v_decide_1268_ == 0)
{
return v___x_1183_;
}
else
{
uint8_t v_decide_1269_; 
v_decide_1269_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_rhs_1263_, v_rhs_1266_);
if (v_decide_1269_ == 0)
{
return v___x_1183_;
}
else
{
return v___x_1267_;
}
}
}
}
else
{
return v___x_1183_;
}
}
}
}
}
v___jp_1270_:
{
switch(lean_obj_tag(v_r_1180_))
{
case 0:
{
uint64_t v_hashCode_1272_; 
v_hashCode_1272_ = lean_ctor_get_uint64(v_r_1180_, sizeof(void*)*2);
v___y_1185_ = v___y_1271_;
v___y_1186_ = v_hashCode_1272_;
goto v___jp_1184_;
}
case 1:
{
uint64_t v_hashCode_1273_; 
v_hashCode_1273_ = lean_ctor_get_uint64(v_r_1180_, sizeof(void*)*2);
v___y_1185_ = v___y_1271_;
v___y_1186_ = v_hashCode_1273_;
goto v___jp_1184_;
}
case 3:
{
uint64_t v_hashCode_1274_; 
v_hashCode_1274_ = lean_ctor_get_uint64(v_r_1180_, sizeof(void*)*3);
v___y_1185_ = v___y_1271_;
v___y_1186_ = v_hashCode_1274_;
goto v___jp_1184_;
}
case 4:
{
uint64_t v_hashCode_1275_; 
v_hashCode_1275_ = lean_ctor_get_uint64(v_r_1180_, sizeof(void*)*3);
v___y_1185_ = v___y_1271_;
v___y_1186_ = v_hashCode_1275_;
goto v___jp_1184_;
}
case 5:
{
uint64_t v_hashCode_1276_; 
v_hashCode_1276_ = lean_ctor_get_uint64(v_r_1180_, sizeof(void*)*5);
v___y_1185_ = v___y_1271_;
v___y_1186_ = v_hashCode_1276_;
goto v___jp_1184_;
}
default: 
{
uint64_t v_hashCode_1277_; 
v_hashCode_1277_ = lean_ctor_get_uint64(v_r_1180_, sizeof(void*)*4);
v___y_1185_ = v___y_1271_;
v___y_1186_ = v_hashCode_1277_;
goto v___jp_1184_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_decEq___redArg___boxed(lean_object* v_l_1284_, lean_object* v_r_1285_){
_start:
{
uint8_t v_res_1286_; lean_object* v_r_1287_; 
v_res_1286_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_l_1284_, v_r_1285_);
lean_dec_ref(v_r_1285_);
lean_dec_ref(v_l_1284_);
v_r_1287_ = lean_box(v_res_1286_);
return v_r_1287_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVExpr_decEq(lean_object* v_w_1288_, lean_object* v_l_1289_, lean_object* v_r_1290_){
_start:
{
uint8_t v___x_1291_; 
v___x_1291_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_l_1289_, v_r_1290_);
return v___x_1291_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_decEq___boxed(lean_object* v_w_1292_, lean_object* v_l_1293_, lean_object* v_r_1294_){
_start:
{
uint8_t v_res_1295_; lean_object* v_r_1296_; 
v_res_1295_ = l_Std_Tactic_BVDecide_BVExpr_decEq(v_w_1292_, v_l_1293_, v_r_1294_);
lean_dec_ref(v_r_1294_);
lean_dec_ref(v_l_1293_);
lean_dec(v_w_1292_);
v_r_1296_ = lean_box(v_res_1295_);
return v_r_1296_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_toString(lean_object* v_w_1306_, lean_object* v_x_1307_){
_start:
{
switch(lean_obj_tag(v_x_1307_))
{
case 0:
{
lean_object* v_idx_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; 
v_idx_1308_ = lean_ctor_get(v_x_1307_, 1);
lean_inc(v_idx_1308_);
lean_dec_ref_known(v_x_1307_, 2);
v___x_1309_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__1));
v___x_1310_ = l_Nat_reprFast(v_idx_1308_);
lean_dec(v_idx_1308_);
v___x_1311_ = lean_string_append(v___x_1309_, v___x_1310_);
lean_dec_ref(v___x_1310_);
return v___x_1311_;
}
case 1:
{
lean_object* v_val_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
v_val_1312_ = lean_ctor_get(v_x_1307_, 1);
lean_inc(v_val_1312_);
lean_dec_ref_known(v_x_1307_, 2);
v___x_1313_ = l_BitVec_repr(v_w_1306_, v_val_1312_);
v___x_1314_ = l_Std_Format_defWidth;
v___x_1315_ = lean_unsigned_to_nat(0u);
v___x_1316_ = l_Std_Format_pretty(v___x_1313_, v___x_1314_, v___x_1315_, v___x_1315_);
return v___x_1316_;
}
case 2:
{
lean_object* v_w_1317_; lean_object* v_start_1318_; lean_object* v_expr_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; 
v_w_1317_ = lean_ctor_get(v_x_1307_, 0);
lean_inc(v_w_1317_);
v_start_1318_ = lean_ctor_get(v_x_1307_, 1);
lean_inc(v_start_1318_);
v_expr_1319_ = lean_ctor_get(v_x_1307_, 3);
lean_inc_ref(v_expr_1319_);
lean_dec_ref_known(v_x_1307_, 4);
v___x_1320_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1317_, v_expr_1319_);
lean_dec(v_w_1317_);
v___x_1321_ = ((lean_object*)(l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__1));
v___x_1322_ = lean_string_append(v___x_1320_, v___x_1321_);
v___x_1323_ = l_Nat_reprFast(v_start_1318_);
lean_dec(v_start_1318_);
v___x_1324_ = lean_string_append(v___x_1322_, v___x_1323_);
lean_dec_ref(v___x_1323_);
v___x_1325_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__0));
v___x_1326_ = lean_string_append(v___x_1324_, v___x_1325_);
v___x_1327_ = l_Nat_reprFast(v_w_1306_);
v___x_1328_ = lean_string_append(v___x_1326_, v___x_1327_);
lean_dec_ref(v___x_1327_);
v___x_1329_ = ((lean_object*)(l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__2));
v___x_1330_ = lean_string_append(v___x_1328_, v___x_1329_);
return v___x_1330_;
}
case 3:
{
lean_object* v_lhs_1331_; uint8_t v_op_1332_; lean_object* v_rhs_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; 
v_lhs_1331_ = lean_ctor_get(v_x_1307_, 1);
lean_inc_ref(v_lhs_1331_);
v_op_1332_ = lean_ctor_get_uint8(v_x_1307_, sizeof(void*)*3 + 8);
v_rhs_1333_ = lean_ctor_get(v_x_1307_, 2);
lean_inc_ref(v_rhs_1333_);
lean_dec_ref_known(v_x_1307_, 3);
v___x_1334_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_1335_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1306_, v_lhs_1331_);
v___x_1336_ = lean_string_append(v___x_1334_, v___x_1335_);
lean_dec_ref(v___x_1335_);
v___x_1337_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__2));
v___x_1338_ = lean_string_append(v___x_1336_, v___x_1337_);
v___x_1339_ = l_Std_Tactic_BVDecide_BVBinOp_toString(v_op_1332_);
v___x_1340_ = lean_string_append(v___x_1338_, v___x_1339_);
lean_dec_ref(v___x_1339_);
v___x_1341_ = lean_string_append(v___x_1340_, v___x_1337_);
v___x_1342_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1306_, v_rhs_1333_);
v___x_1343_ = lean_string_append(v___x_1341_, v___x_1342_);
lean_dec_ref(v___x_1342_);
v___x_1344_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1345_ = lean_string_append(v___x_1343_, v___x_1344_);
return v___x_1345_;
}
case 4:
{
lean_object* v_op_1346_; lean_object* v_operand_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; 
v_op_1346_ = lean_ctor_get(v_x_1307_, 1);
lean_inc(v_op_1346_);
v_operand_1347_ = lean_ctor_get(v_x_1307_, 2);
lean_inc_ref(v_operand_1347_);
lean_dec_ref_known(v_x_1307_, 3);
v___x_1348_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_1349_ = l_Std_Tactic_BVDecide_BVUnOp_toString(v_op_1346_);
lean_dec(v_op_1346_);
v___x_1350_ = lean_string_append(v___x_1348_, v___x_1349_);
lean_dec_ref(v___x_1349_);
v___x_1351_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__2));
v___x_1352_ = lean_string_append(v___x_1350_, v___x_1351_);
v___x_1353_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1306_, v_operand_1347_);
v___x_1354_ = lean_string_append(v___x_1352_, v___x_1353_);
lean_dec_ref(v___x_1353_);
v___x_1355_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1356_ = lean_string_append(v___x_1354_, v___x_1355_);
return v___x_1356_;
}
case 5:
{
lean_object* v_l_1357_; lean_object* v_r_1358_; lean_object* v_lhs_1359_; lean_object* v_rhs_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; 
v_l_1357_ = lean_ctor_get(v_x_1307_, 0);
lean_inc(v_l_1357_);
v_r_1358_ = lean_ctor_get(v_x_1307_, 1);
lean_inc(v_r_1358_);
v_lhs_1359_ = lean_ctor_get(v_x_1307_, 3);
lean_inc_ref(v_lhs_1359_);
v_rhs_1360_ = lean_ctor_get(v_x_1307_, 4);
lean_inc_ref(v_rhs_1360_);
lean_dec_ref_known(v_x_1307_, 5);
v___x_1361_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_1362_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_l_1357_, v_lhs_1359_);
lean_dec(v_l_1357_);
v___x_1363_ = lean_string_append(v___x_1361_, v___x_1362_);
lean_dec_ref(v___x_1362_);
v___x_1364_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__4));
v___x_1365_ = lean_string_append(v___x_1363_, v___x_1364_);
v___x_1366_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_r_1358_, v_rhs_1360_);
lean_dec(v_r_1358_);
v___x_1367_ = lean_string_append(v___x_1365_, v___x_1366_);
lean_dec_ref(v___x_1366_);
v___x_1368_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1369_ = lean_string_append(v___x_1367_, v___x_1368_);
return v___x_1369_;
}
case 6:
{
lean_object* v_w_1370_; lean_object* v_n_1371_; lean_object* v_expr_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; 
v_w_1370_ = lean_ctor_get(v_x_1307_, 0);
lean_inc(v_w_1370_);
v_n_1371_ = lean_ctor_get(v_x_1307_, 2);
lean_inc(v_n_1371_);
v_expr_1372_ = lean_ctor_get(v_x_1307_, 3);
lean_inc_ref(v_expr_1372_);
lean_dec_ref_known(v_x_1307_, 4);
v___x_1373_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__5));
v___x_1374_ = l_Nat_reprFast(v_n_1371_);
lean_dec(v_n_1371_);
v___x_1375_ = lean_string_append(v___x_1373_, v___x_1374_);
lean_dec_ref(v___x_1374_);
v___x_1376_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__2));
v___x_1377_ = lean_string_append(v___x_1375_, v___x_1376_);
v___x_1378_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1370_, v_expr_1372_);
lean_dec(v_w_1370_);
v___x_1379_ = lean_string_append(v___x_1377_, v___x_1378_);
lean_dec_ref(v___x_1378_);
v___x_1380_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1381_ = lean_string_append(v___x_1379_, v___x_1380_);
return v___x_1381_;
}
case 7:
{
lean_object* v_n_1382_; lean_object* v_lhs_1383_; lean_object* v_rhs_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; 
v_n_1382_ = lean_ctor_get(v_x_1307_, 1);
lean_inc(v_n_1382_);
v_lhs_1383_ = lean_ctor_get(v_x_1307_, 2);
lean_inc_ref(v_lhs_1383_);
v_rhs_1384_ = lean_ctor_get(v_x_1307_, 3);
lean_inc_ref(v_rhs_1384_);
lean_dec_ref_known(v_x_1307_, 4);
v___x_1385_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_1386_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1306_, v_lhs_1383_);
v___x_1387_ = lean_string_append(v___x_1385_, v___x_1386_);
lean_dec_ref(v___x_1386_);
v___x_1388_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__6));
v___x_1389_ = lean_string_append(v___x_1387_, v___x_1388_);
v___x_1390_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_n_1382_, v_rhs_1384_);
lean_dec(v_n_1382_);
v___x_1391_ = lean_string_append(v___x_1389_, v___x_1390_);
lean_dec_ref(v___x_1390_);
v___x_1392_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1393_ = lean_string_append(v___x_1391_, v___x_1392_);
return v___x_1393_;
}
case 8:
{
lean_object* v_n_1394_; lean_object* v_lhs_1395_; lean_object* v_rhs_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; 
v_n_1394_ = lean_ctor_get(v_x_1307_, 1);
lean_inc(v_n_1394_);
v_lhs_1395_ = lean_ctor_get(v_x_1307_, 2);
lean_inc_ref(v_lhs_1395_);
v_rhs_1396_ = lean_ctor_get(v_x_1307_, 3);
lean_inc_ref(v_rhs_1396_);
lean_dec_ref_known(v_x_1307_, 4);
v___x_1397_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_1398_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1306_, v_lhs_1395_);
v___x_1399_ = lean_string_append(v___x_1397_, v___x_1398_);
lean_dec_ref(v___x_1398_);
v___x_1400_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__7));
v___x_1401_ = lean_string_append(v___x_1399_, v___x_1400_);
v___x_1402_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_n_1394_, v_rhs_1396_);
lean_dec(v_n_1394_);
v___x_1403_ = lean_string_append(v___x_1401_, v___x_1402_);
lean_dec_ref(v___x_1402_);
v___x_1404_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1405_ = lean_string_append(v___x_1403_, v___x_1404_);
return v___x_1405_;
}
default: 
{
lean_object* v_n_1406_; lean_object* v_lhs_1407_; lean_object* v_rhs_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; 
v_n_1406_ = lean_ctor_get(v_x_1307_, 1);
lean_inc(v_n_1406_);
v_lhs_1407_ = lean_ctor_get(v_x_1307_, 2);
lean_inc_ref(v_lhs_1407_);
v_rhs_1408_ = lean_ctor_get(v_x_1307_, 3);
lean_inc_ref(v_rhs_1408_);
lean_dec_ref_known(v_x_1307_, 4);
v___x_1409_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_1410_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1306_, v_lhs_1407_);
v___x_1411_ = lean_string_append(v___x_1409_, v___x_1410_);
lean_dec_ref(v___x_1410_);
v___x_1412_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__8));
v___x_1413_ = lean_string_append(v___x_1411_, v___x_1412_);
v___x_1414_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_n_1406_, v_rhs_1408_);
lean_dec(v_n_1406_);
v___x_1415_ = lean_string_append(v___x_1413_, v___x_1414_);
lean_dec_ref(v___x_1414_);
v___x_1416_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1417_ = lean_string_append(v___x_1415_, v___x_1416_);
return v___x_1417_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_toString___boxed(lean_object* v_w_1418_, lean_object* v_x_1419_){
_start:
{
lean_object* v_res_1420_; 
v_res_1420_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1418_, v_x_1419_);
lean_dec(v_w_1418_);
return v_res_1420_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instToString(lean_object* v_w_1421_){
_start:
{
lean_object* v___x_1422_; 
v___x_1422_ = lean_alloc_closure((void*)(l_Std_Tactic_BVDecide_BVExpr_toString___boxed), 2, 1);
lean_closure_set(v___x_1422_, 0, v_w_1421_);
return v___x_1422_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec_hash(lean_object* v_x_1427_){
_start:
{
lean_object* v_w_1428_; lean_object* v_bv_1429_; uint64_t v___x_1430_; uint64_t v___x_1431_; uint64_t v___x_1432_; uint64_t v___x_1433_; uint64_t v___x_1434_; 
v_w_1428_ = lean_ctor_get(v_x_1427_, 0);
v_bv_1429_ = lean_ctor_get(v_x_1427_, 1);
v___x_1430_ = 0ULL;
v___x_1431_ = lean_uint64_of_nat(v_w_1428_);
v___x_1432_ = lean_uint64_mix_hash(v___x_1430_, v___x_1431_);
v___x_1433_ = l_BitVec_hash(v_w_1428_, v_bv_1429_);
v___x_1434_ = lean_uint64_mix_hash(v___x_1432_, v___x_1433_);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec_hash___boxed(lean_object* v_x_1435_){
_start:
{
uint64_t v_res_1436_; lean_object* v_r_1437_; 
v_res_1436_ = l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec_hash(v_x_1435_);
lean_dec_ref(v_x_1435_);
v_r_1437_ = lean_box_uint64(v_res_1436_);
return v_r_1437_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec_decEq(lean_object* v_x_1440_, lean_object* v_x_1441_){
_start:
{
lean_object* v_w_1442_; lean_object* v_bv_1443_; lean_object* v_w_1444_; lean_object* v_bv_1445_; uint8_t v___x_1446_; 
v_w_1442_ = lean_ctor_get(v_x_1440_, 0);
v_bv_1443_ = lean_ctor_get(v_x_1440_, 1);
v_w_1444_ = lean_ctor_get(v_x_1441_, 0);
v_bv_1445_ = lean_ctor_get(v_x_1441_, 1);
v___x_1446_ = lean_nat_dec_eq(v_w_1442_, v_w_1444_);
if (v___x_1446_ == 0)
{
return v___x_1446_;
}
else
{
uint8_t v___x_1447_; 
v___x_1447_ = lean_nat_dec_eq(v_bv_1443_, v_bv_1445_);
return v___x_1447_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec_decEq___boxed(lean_object* v_x_1448_, lean_object* v_x_1449_){
_start:
{
uint8_t v_res_1450_; lean_object* v_r_1451_; 
v_res_1450_ = l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec_decEq(v_x_1448_, v_x_1449_);
lean_dec_ref(v_x_1449_);
lean_dec_ref(v_x_1448_);
v_r_1451_ = lean_box(v_res_1450_);
return v_r_1451_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec(lean_object* v_x_1452_, lean_object* v_x_1453_){
_start:
{
uint8_t v___x_1454_; 
v___x_1454_ = l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec_decEq(v_x_1452_, v_x_1453_);
return v___x_1454_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec___boxed(lean_object* v_x_1455_, lean_object* v_x_1456_){
_start:
{
uint8_t v_res_1457_; lean_object* v_r_1458_; 
v_res_1457_ = l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec(v_x_1455_, v_x_1456_);
lean_dec_ref(v_x_1456_);
lean_dec_ref(v_x_1455_);
v_r_1458_ = lean_box(v_res_1457_);
return v_r_1458_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_Assignment_get(lean_object* v_assign_1459_, lean_object* v_idx_1460_){
_start:
{
lean_object* v___x_1461_; 
v___x_1461_ = l_Lean_RArray_getImpl___redArg(v_assign_1459_, v_idx_1460_);
return v___x_1461_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_Assignment_get___boxed(lean_object* v_assign_1462_, lean_object* v_idx_1463_){
_start:
{
lean_object* v_res_1464_; 
v_res_1464_ = l_Std_Tactic_BVDecide_BVExpr_Assignment_get(v_assign_1462_, v_idx_1463_);
lean_dec(v_idx_1463_);
lean_dec_ref(v_assign_1462_);
return v_res_1464_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_eval(lean_object* v_w_1465_, lean_object* v_assign_1466_, lean_object* v_x_1467_){
_start:
{
switch(lean_obj_tag(v_x_1467_))
{
case 0:
{
lean_object* v_idx_1468_; lean_object* v_packedBv_1469_; lean_object* v_w_1470_; lean_object* v_bv_1471_; uint8_t v___x_1472_; 
v_idx_1468_ = lean_ctor_get(v_x_1467_, 1);
lean_inc(v_idx_1468_);
lean_dec_ref_known(v_x_1467_, 2);
v_packedBv_1469_ = l_Lean_RArray_getImpl___redArg(v_assign_1466_, v_idx_1468_);
lean_dec(v_idx_1468_);
v_w_1470_ = lean_ctor_get(v_packedBv_1469_, 0);
lean_inc(v_w_1470_);
v_bv_1471_ = lean_ctor_get(v_packedBv_1469_, 1);
lean_inc(v_bv_1471_);
lean_dec(v_packedBv_1469_);
v___x_1472_ = lean_nat_dec_eq(v_w_1470_, v_w_1465_);
if (v___x_1472_ == 0)
{
lean_object* v___x_1473_; 
v___x_1473_ = l_BitVec_setWidth(v_w_1470_, v_w_1465_, v_bv_1471_);
lean_dec(v_bv_1471_);
lean_dec(v_w_1465_);
lean_dec(v_w_1470_);
return v___x_1473_;
}
else
{
lean_dec(v_w_1470_);
lean_dec(v_w_1465_);
return v_bv_1471_;
}
}
case 1:
{
lean_object* v_val_1474_; 
lean_dec(v_w_1465_);
v_val_1474_ = lean_ctor_get(v_x_1467_, 1);
lean_inc(v_val_1474_);
lean_dec_ref_known(v_x_1467_, 2);
return v_val_1474_;
}
case 2:
{
lean_object* v_w_1475_; lean_object* v_start_1476_; lean_object* v_expr_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; 
v_w_1475_ = lean_ctor_get(v_x_1467_, 0);
lean_inc(v_w_1475_);
v_start_1476_ = lean_ctor_get(v_x_1467_, 1);
lean_inc(v_start_1476_);
v_expr_1477_ = lean_ctor_get(v_x_1467_, 3);
lean_inc_ref(v_expr_1477_);
lean_dec_ref_known(v_x_1467_, 4);
v___x_1478_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1475_, v_assign_1466_, v_expr_1477_);
v___x_1479_ = l_BitVec_extractLsb_x27___redArg(v_start_1476_, v_w_1465_, v___x_1478_);
lean_dec(v___x_1478_);
lean_dec(v_w_1465_);
lean_dec(v_start_1476_);
return v___x_1479_;
}
case 3:
{
lean_object* v_lhs_1480_; uint8_t v_op_1481_; lean_object* v_rhs_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; 
v_lhs_1480_ = lean_ctor_get(v_x_1467_, 1);
lean_inc_ref(v_lhs_1480_);
v_op_1481_ = lean_ctor_get_uint8(v_x_1467_, sizeof(void*)*3 + 8);
v_rhs_1482_ = lean_ctor_get(v_x_1467_, 2);
lean_inc_ref(v_rhs_1482_);
lean_dec_ref_known(v_x_1467_, 3);
lean_inc_n(v_w_1465_, 2);
v___x_1483_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1465_, v_assign_1466_, v_lhs_1480_);
v___x_1484_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1465_, v_assign_1466_, v_rhs_1482_);
v___x_1485_ = l_Std_Tactic_BVDecide_BVBinOp_eval(v_w_1465_, v_op_1481_, v___x_1483_, v___x_1484_);
lean_dec(v___x_1484_);
lean_dec(v___x_1483_);
lean_dec(v_w_1465_);
return v___x_1485_;
}
case 4:
{
lean_object* v_op_1486_; lean_object* v_operand_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; 
v_op_1486_ = lean_ctor_get(v_x_1467_, 1);
lean_inc(v_op_1486_);
v_operand_1487_ = lean_ctor_get(v_x_1467_, 2);
lean_inc_ref(v_operand_1487_);
lean_dec_ref_known(v_x_1467_, 3);
lean_inc(v_w_1465_);
v___x_1488_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1465_, v_assign_1466_, v_operand_1487_);
v___x_1489_ = l_Std_Tactic_BVDecide_BVUnOp_eval(v_w_1465_, v_op_1486_, v___x_1488_);
lean_dec(v_op_1486_);
return v___x_1489_;
}
case 5:
{
lean_object* v_l_1490_; lean_object* v_r_1491_; lean_object* v_lhs_1492_; lean_object* v_rhs_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; 
lean_dec(v_w_1465_);
v_l_1490_ = lean_ctor_get(v_x_1467_, 0);
lean_inc(v_l_1490_);
v_r_1491_ = lean_ctor_get(v_x_1467_, 1);
lean_inc_n(v_r_1491_, 2);
v_lhs_1492_ = lean_ctor_get(v_x_1467_, 3);
lean_inc_ref(v_lhs_1492_);
v_rhs_1493_ = lean_ctor_get(v_x_1467_, 4);
lean_inc_ref(v_rhs_1493_);
lean_dec_ref_known(v_x_1467_, 5);
v___x_1494_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_l_1490_, v_assign_1466_, v_lhs_1492_);
v___x_1495_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_r_1491_, v_assign_1466_, v_rhs_1493_);
v___x_1496_ = l_BitVec_append___redArg(v_r_1491_, v___x_1494_, v___x_1495_);
lean_dec(v___x_1495_);
lean_dec(v___x_1494_);
lean_dec(v_r_1491_);
return v___x_1496_;
}
case 6:
{
lean_object* v_w_1497_; lean_object* v_n_1498_; lean_object* v_expr_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; 
lean_dec(v_w_1465_);
v_w_1497_ = lean_ctor_get(v_x_1467_, 0);
lean_inc_n(v_w_1497_, 2);
v_n_1498_ = lean_ctor_get(v_x_1467_, 2);
lean_inc(v_n_1498_);
v_expr_1499_ = lean_ctor_get(v_x_1467_, 3);
lean_inc_ref(v_expr_1499_);
lean_dec_ref_known(v_x_1467_, 4);
v___x_1500_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1497_, v_assign_1466_, v_expr_1499_);
v___x_1501_ = l_BitVec_replicate(v_w_1497_, v_n_1498_, v___x_1500_);
lean_dec(v___x_1500_);
lean_dec(v_n_1498_);
lean_dec(v_w_1497_);
return v___x_1501_;
}
case 7:
{
lean_object* v_n_1502_; lean_object* v_lhs_1503_; lean_object* v_rhs_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
v_n_1502_ = lean_ctor_get(v_x_1467_, 1);
lean_inc(v_n_1502_);
v_lhs_1503_ = lean_ctor_get(v_x_1467_, 2);
lean_inc_ref(v_lhs_1503_);
v_rhs_1504_ = lean_ctor_get(v_x_1467_, 3);
lean_inc_ref(v_rhs_1504_);
lean_dec_ref_known(v_x_1467_, 4);
lean_inc(v_w_1465_);
v___x_1505_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1465_, v_assign_1466_, v_lhs_1503_);
v___x_1506_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_n_1502_, v_assign_1466_, v_rhs_1504_);
v___x_1507_ = l_BitVec_shiftLeft(v_w_1465_, v___x_1505_, v___x_1506_);
lean_dec(v___x_1506_);
lean_dec(v___x_1505_);
lean_dec(v_w_1465_);
return v___x_1507_;
}
case 8:
{
lean_object* v_n_1508_; lean_object* v_lhs_1509_; lean_object* v_rhs_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; 
v_n_1508_ = lean_ctor_get(v_x_1467_, 1);
lean_inc(v_n_1508_);
v_lhs_1509_ = lean_ctor_get(v_x_1467_, 2);
lean_inc_ref(v_lhs_1509_);
v_rhs_1510_ = lean_ctor_get(v_x_1467_, 3);
lean_inc_ref(v_rhs_1510_);
lean_dec_ref_known(v_x_1467_, 4);
v___x_1511_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1465_, v_assign_1466_, v_lhs_1509_);
v___x_1512_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_n_1508_, v_assign_1466_, v_rhs_1510_);
v___x_1513_ = lean_nat_shiftr(v___x_1511_, v___x_1512_);
lean_dec(v___x_1512_);
lean_dec(v___x_1511_);
return v___x_1513_;
}
default: 
{
lean_object* v_n_1514_; lean_object* v_lhs_1515_; lean_object* v_rhs_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; 
v_n_1514_ = lean_ctor_get(v_x_1467_, 1);
lean_inc(v_n_1514_);
v_lhs_1515_ = lean_ctor_get(v_x_1467_, 2);
lean_inc_ref(v_lhs_1515_);
v_rhs_1516_ = lean_ctor_get(v_x_1467_, 3);
lean_inc_ref(v_rhs_1516_);
lean_dec_ref_known(v_x_1467_, 4);
lean_inc(v_w_1465_);
v___x_1517_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1465_, v_assign_1466_, v_lhs_1515_);
v___x_1518_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_n_1514_, v_assign_1466_, v_rhs_1516_);
v___x_1519_ = l_BitVec_sshiftRight(v_w_1465_, v___x_1517_, v___x_1518_);
lean_dec(v___x_1518_);
lean_dec(v_w_1465_);
return v___x_1519_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_eval___boxed(lean_object* v_w_1520_, lean_object* v_assign_1521_, lean_object* v_x_1522_){
_start:
{
lean_object* v_res_1523_; 
v_res_1523_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1520_, v_assign_1521_, v_x_1522_);
lean_dec_ref(v_assign_1521_);
return v_res_1523_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_toString_match__1_splitter___redArg(lean_object* v_w_1524_, lean_object* v_x_1525_, lean_object* v_h__1_1526_, lean_object* v_h__2_1527_, lean_object* v_h__3_1528_, lean_object* v_h__4_1529_, lean_object* v_h__5_1530_, lean_object* v_h__6_1531_, lean_object* v_h__7_1532_, lean_object* v_h__8_1533_, lean_object* v_h__9_1534_, lean_object* v_h__10_1535_){
_start:
{
switch(lean_obj_tag(v_x_1525_))
{
case 0:
{
lean_object* v_idx_1536_; lean_object* v___x_1537_; 
lean_dec(v_h__10_1535_);
lean_dec(v_h__9_1534_);
lean_dec(v_h__8_1533_);
lean_dec(v_h__7_1532_);
lean_dec(v_h__6_1531_);
lean_dec(v_h__5_1530_);
lean_dec(v_h__4_1529_);
lean_dec(v_h__3_1528_);
lean_dec(v_h__2_1527_);
v_idx_1536_ = lean_ctor_get(v_x_1525_, 1);
lean_inc(v_idx_1536_);
lean_dec_ref_known(v_x_1525_, 2);
v___x_1537_ = lean_apply_2(v_h__1_1526_, v_w_1524_, v_idx_1536_);
return v___x_1537_;
}
case 1:
{
lean_object* v_val_1538_; lean_object* v___x_1539_; 
lean_dec(v_h__10_1535_);
lean_dec(v_h__9_1534_);
lean_dec(v_h__8_1533_);
lean_dec(v_h__7_1532_);
lean_dec(v_h__6_1531_);
lean_dec(v_h__5_1530_);
lean_dec(v_h__4_1529_);
lean_dec(v_h__3_1528_);
lean_dec(v_h__1_1526_);
v_val_1538_ = lean_ctor_get(v_x_1525_, 1);
lean_inc(v_val_1538_);
lean_dec_ref_known(v_x_1525_, 2);
v___x_1539_ = lean_apply_2(v_h__2_1527_, v_w_1524_, v_val_1538_);
return v___x_1539_;
}
case 2:
{
lean_object* v_w_1540_; lean_object* v_start_1541_; lean_object* v_expr_1542_; lean_object* v___x_1543_; 
lean_dec(v_h__10_1535_);
lean_dec(v_h__9_1534_);
lean_dec(v_h__8_1533_);
lean_dec(v_h__7_1532_);
lean_dec(v_h__6_1531_);
lean_dec(v_h__5_1530_);
lean_dec(v_h__4_1529_);
lean_dec(v_h__2_1527_);
lean_dec(v_h__1_1526_);
v_w_1540_ = lean_ctor_get(v_x_1525_, 0);
lean_inc(v_w_1540_);
v_start_1541_ = lean_ctor_get(v_x_1525_, 1);
lean_inc(v_start_1541_);
v_expr_1542_ = lean_ctor_get(v_x_1525_, 3);
lean_inc_ref(v_expr_1542_);
lean_dec_ref_known(v_x_1525_, 4);
v___x_1543_ = lean_apply_4(v_h__3_1528_, v_w_1524_, v_w_1540_, v_start_1541_, v_expr_1542_);
return v___x_1543_;
}
case 3:
{
lean_object* v_lhs_1544_; uint8_t v_op_1545_; lean_object* v_rhs_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; 
lean_dec(v_h__10_1535_);
lean_dec(v_h__9_1534_);
lean_dec(v_h__8_1533_);
lean_dec(v_h__7_1532_);
lean_dec(v_h__6_1531_);
lean_dec(v_h__5_1530_);
lean_dec(v_h__3_1528_);
lean_dec(v_h__2_1527_);
lean_dec(v_h__1_1526_);
v_lhs_1544_ = lean_ctor_get(v_x_1525_, 1);
lean_inc_ref(v_lhs_1544_);
v_op_1545_ = lean_ctor_get_uint8(v_x_1525_, sizeof(void*)*3 + 8);
v_rhs_1546_ = lean_ctor_get(v_x_1525_, 2);
lean_inc_ref(v_rhs_1546_);
lean_dec_ref_known(v_x_1525_, 3);
v___x_1547_ = lean_box(v_op_1545_);
v___x_1548_ = lean_apply_4(v_h__4_1529_, v_w_1524_, v_lhs_1544_, v___x_1547_, v_rhs_1546_);
return v___x_1548_;
}
case 4:
{
lean_object* v_op_1549_; lean_object* v_operand_1550_; lean_object* v___x_1551_; 
lean_dec(v_h__10_1535_);
lean_dec(v_h__9_1534_);
lean_dec(v_h__8_1533_);
lean_dec(v_h__7_1532_);
lean_dec(v_h__6_1531_);
lean_dec(v_h__4_1529_);
lean_dec(v_h__3_1528_);
lean_dec(v_h__2_1527_);
lean_dec(v_h__1_1526_);
v_op_1549_ = lean_ctor_get(v_x_1525_, 1);
lean_inc(v_op_1549_);
v_operand_1550_ = lean_ctor_get(v_x_1525_, 2);
lean_inc_ref(v_operand_1550_);
lean_dec_ref_known(v_x_1525_, 3);
v___x_1551_ = lean_apply_3(v_h__5_1530_, v_w_1524_, v_op_1549_, v_operand_1550_);
return v___x_1551_;
}
case 5:
{
lean_object* v_l_1552_; lean_object* v_r_1553_; lean_object* v_lhs_1554_; lean_object* v_rhs_1555_; lean_object* v___x_1556_; 
lean_dec(v_h__10_1535_);
lean_dec(v_h__9_1534_);
lean_dec(v_h__8_1533_);
lean_dec(v_h__7_1532_);
lean_dec(v_h__5_1530_);
lean_dec(v_h__4_1529_);
lean_dec(v_h__3_1528_);
lean_dec(v_h__2_1527_);
lean_dec(v_h__1_1526_);
v_l_1552_ = lean_ctor_get(v_x_1525_, 0);
lean_inc(v_l_1552_);
v_r_1553_ = lean_ctor_get(v_x_1525_, 1);
lean_inc(v_r_1553_);
v_lhs_1554_ = lean_ctor_get(v_x_1525_, 3);
lean_inc_ref(v_lhs_1554_);
v_rhs_1555_ = lean_ctor_get(v_x_1525_, 4);
lean_inc_ref(v_rhs_1555_);
lean_dec_ref_known(v_x_1525_, 5);
v___x_1556_ = lean_apply_6(v_h__6_1531_, v_w_1524_, v_l_1552_, v_r_1553_, v_lhs_1554_, v_rhs_1555_, lean_box(0));
return v___x_1556_;
}
case 6:
{
lean_object* v_w_1557_; lean_object* v_n_1558_; lean_object* v_expr_1559_; lean_object* v___x_1560_; 
lean_dec(v_h__10_1535_);
lean_dec(v_h__9_1534_);
lean_dec(v_h__8_1533_);
lean_dec(v_h__6_1531_);
lean_dec(v_h__5_1530_);
lean_dec(v_h__4_1529_);
lean_dec(v_h__3_1528_);
lean_dec(v_h__2_1527_);
lean_dec(v_h__1_1526_);
v_w_1557_ = lean_ctor_get(v_x_1525_, 0);
lean_inc(v_w_1557_);
v_n_1558_ = lean_ctor_get(v_x_1525_, 2);
lean_inc(v_n_1558_);
v_expr_1559_ = lean_ctor_get(v_x_1525_, 3);
lean_inc_ref(v_expr_1559_);
lean_dec_ref_known(v_x_1525_, 4);
v___x_1560_ = lean_apply_5(v_h__7_1532_, v_w_1524_, v_w_1557_, v_n_1558_, v_expr_1559_, lean_box(0));
return v___x_1560_;
}
case 7:
{
lean_object* v_n_1561_; lean_object* v_lhs_1562_; lean_object* v_rhs_1563_; lean_object* v___x_1564_; 
lean_dec(v_h__10_1535_);
lean_dec(v_h__9_1534_);
lean_dec(v_h__7_1532_);
lean_dec(v_h__6_1531_);
lean_dec(v_h__5_1530_);
lean_dec(v_h__4_1529_);
lean_dec(v_h__3_1528_);
lean_dec(v_h__2_1527_);
lean_dec(v_h__1_1526_);
v_n_1561_ = lean_ctor_get(v_x_1525_, 1);
lean_inc(v_n_1561_);
v_lhs_1562_ = lean_ctor_get(v_x_1525_, 2);
lean_inc_ref(v_lhs_1562_);
v_rhs_1563_ = lean_ctor_get(v_x_1525_, 3);
lean_inc_ref(v_rhs_1563_);
lean_dec_ref_known(v_x_1525_, 4);
v___x_1564_ = lean_apply_4(v_h__8_1533_, v_w_1524_, v_n_1561_, v_lhs_1562_, v_rhs_1563_);
return v___x_1564_;
}
case 8:
{
lean_object* v_n_1565_; lean_object* v_lhs_1566_; lean_object* v_rhs_1567_; lean_object* v___x_1568_; 
lean_dec(v_h__10_1535_);
lean_dec(v_h__8_1533_);
lean_dec(v_h__7_1532_);
lean_dec(v_h__6_1531_);
lean_dec(v_h__5_1530_);
lean_dec(v_h__4_1529_);
lean_dec(v_h__3_1528_);
lean_dec(v_h__2_1527_);
lean_dec(v_h__1_1526_);
v_n_1565_ = lean_ctor_get(v_x_1525_, 1);
lean_inc(v_n_1565_);
v_lhs_1566_ = lean_ctor_get(v_x_1525_, 2);
lean_inc_ref(v_lhs_1566_);
v_rhs_1567_ = lean_ctor_get(v_x_1525_, 3);
lean_inc_ref(v_rhs_1567_);
lean_dec_ref_known(v_x_1525_, 4);
v___x_1568_ = lean_apply_4(v_h__9_1534_, v_w_1524_, v_n_1565_, v_lhs_1566_, v_rhs_1567_);
return v___x_1568_;
}
default: 
{
lean_object* v_n_1569_; lean_object* v_lhs_1570_; lean_object* v_rhs_1571_; lean_object* v___x_1572_; 
lean_dec(v_h__9_1534_);
lean_dec(v_h__8_1533_);
lean_dec(v_h__7_1532_);
lean_dec(v_h__6_1531_);
lean_dec(v_h__5_1530_);
lean_dec(v_h__4_1529_);
lean_dec(v_h__3_1528_);
lean_dec(v_h__2_1527_);
lean_dec(v_h__1_1526_);
v_n_1569_ = lean_ctor_get(v_x_1525_, 1);
lean_inc(v_n_1569_);
v_lhs_1570_ = lean_ctor_get(v_x_1525_, 2);
lean_inc_ref(v_lhs_1570_);
v_rhs_1571_ = lean_ctor_get(v_x_1525_, 3);
lean_inc_ref(v_rhs_1571_);
lean_dec_ref_known(v_x_1525_, 4);
v___x_1572_ = lean_apply_4(v_h__10_1535_, v_w_1524_, v_n_1569_, v_lhs_1570_, v_rhs_1571_);
return v___x_1572_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_toString_match__1_splitter(lean_object* v_motive_1573_, lean_object* v_w_1574_, lean_object* v_x_1575_, lean_object* v_h__1_1576_, lean_object* v_h__2_1577_, lean_object* v_h__3_1578_, lean_object* v_h__4_1579_, lean_object* v_h__5_1580_, lean_object* v_h__6_1581_, lean_object* v_h__7_1582_, lean_object* v_h__8_1583_, lean_object* v_h__9_1584_, lean_object* v_h__10_1585_){
_start:
{
switch(lean_obj_tag(v_x_1575_))
{
case 0:
{
lean_object* v_idx_1586_; lean_object* v___x_1587_; 
lean_dec(v_h__10_1585_);
lean_dec(v_h__9_1584_);
lean_dec(v_h__8_1583_);
lean_dec(v_h__7_1582_);
lean_dec(v_h__6_1581_);
lean_dec(v_h__5_1580_);
lean_dec(v_h__4_1579_);
lean_dec(v_h__3_1578_);
lean_dec(v_h__2_1577_);
v_idx_1586_ = lean_ctor_get(v_x_1575_, 1);
lean_inc(v_idx_1586_);
lean_dec_ref_known(v_x_1575_, 2);
v___x_1587_ = lean_apply_2(v_h__1_1576_, v_w_1574_, v_idx_1586_);
return v___x_1587_;
}
case 1:
{
lean_object* v_val_1588_; lean_object* v___x_1589_; 
lean_dec(v_h__10_1585_);
lean_dec(v_h__9_1584_);
lean_dec(v_h__8_1583_);
lean_dec(v_h__7_1582_);
lean_dec(v_h__6_1581_);
lean_dec(v_h__5_1580_);
lean_dec(v_h__4_1579_);
lean_dec(v_h__3_1578_);
lean_dec(v_h__1_1576_);
v_val_1588_ = lean_ctor_get(v_x_1575_, 1);
lean_inc(v_val_1588_);
lean_dec_ref_known(v_x_1575_, 2);
v___x_1589_ = lean_apply_2(v_h__2_1577_, v_w_1574_, v_val_1588_);
return v___x_1589_;
}
case 2:
{
lean_object* v_w_1590_; lean_object* v_start_1591_; lean_object* v_expr_1592_; lean_object* v___x_1593_; 
lean_dec(v_h__10_1585_);
lean_dec(v_h__9_1584_);
lean_dec(v_h__8_1583_);
lean_dec(v_h__7_1582_);
lean_dec(v_h__6_1581_);
lean_dec(v_h__5_1580_);
lean_dec(v_h__4_1579_);
lean_dec(v_h__2_1577_);
lean_dec(v_h__1_1576_);
v_w_1590_ = lean_ctor_get(v_x_1575_, 0);
lean_inc(v_w_1590_);
v_start_1591_ = lean_ctor_get(v_x_1575_, 1);
lean_inc(v_start_1591_);
v_expr_1592_ = lean_ctor_get(v_x_1575_, 3);
lean_inc_ref(v_expr_1592_);
lean_dec_ref_known(v_x_1575_, 4);
v___x_1593_ = lean_apply_4(v_h__3_1578_, v_w_1574_, v_w_1590_, v_start_1591_, v_expr_1592_);
return v___x_1593_;
}
case 3:
{
lean_object* v_lhs_1594_; uint8_t v_op_1595_; lean_object* v_rhs_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; 
lean_dec(v_h__10_1585_);
lean_dec(v_h__9_1584_);
lean_dec(v_h__8_1583_);
lean_dec(v_h__7_1582_);
lean_dec(v_h__6_1581_);
lean_dec(v_h__5_1580_);
lean_dec(v_h__3_1578_);
lean_dec(v_h__2_1577_);
lean_dec(v_h__1_1576_);
v_lhs_1594_ = lean_ctor_get(v_x_1575_, 1);
lean_inc_ref(v_lhs_1594_);
v_op_1595_ = lean_ctor_get_uint8(v_x_1575_, sizeof(void*)*3 + 8);
v_rhs_1596_ = lean_ctor_get(v_x_1575_, 2);
lean_inc_ref(v_rhs_1596_);
lean_dec_ref_known(v_x_1575_, 3);
v___x_1597_ = lean_box(v_op_1595_);
v___x_1598_ = lean_apply_4(v_h__4_1579_, v_w_1574_, v_lhs_1594_, v___x_1597_, v_rhs_1596_);
return v___x_1598_;
}
case 4:
{
lean_object* v_op_1599_; lean_object* v_operand_1600_; lean_object* v___x_1601_; 
lean_dec(v_h__10_1585_);
lean_dec(v_h__9_1584_);
lean_dec(v_h__8_1583_);
lean_dec(v_h__7_1582_);
lean_dec(v_h__6_1581_);
lean_dec(v_h__4_1579_);
lean_dec(v_h__3_1578_);
lean_dec(v_h__2_1577_);
lean_dec(v_h__1_1576_);
v_op_1599_ = lean_ctor_get(v_x_1575_, 1);
lean_inc(v_op_1599_);
v_operand_1600_ = lean_ctor_get(v_x_1575_, 2);
lean_inc_ref(v_operand_1600_);
lean_dec_ref_known(v_x_1575_, 3);
v___x_1601_ = lean_apply_3(v_h__5_1580_, v_w_1574_, v_op_1599_, v_operand_1600_);
return v___x_1601_;
}
case 5:
{
lean_object* v_l_1602_; lean_object* v_r_1603_; lean_object* v_lhs_1604_; lean_object* v_rhs_1605_; lean_object* v___x_1606_; 
lean_dec(v_h__10_1585_);
lean_dec(v_h__9_1584_);
lean_dec(v_h__8_1583_);
lean_dec(v_h__7_1582_);
lean_dec(v_h__5_1580_);
lean_dec(v_h__4_1579_);
lean_dec(v_h__3_1578_);
lean_dec(v_h__2_1577_);
lean_dec(v_h__1_1576_);
v_l_1602_ = lean_ctor_get(v_x_1575_, 0);
lean_inc(v_l_1602_);
v_r_1603_ = lean_ctor_get(v_x_1575_, 1);
lean_inc(v_r_1603_);
v_lhs_1604_ = lean_ctor_get(v_x_1575_, 3);
lean_inc_ref(v_lhs_1604_);
v_rhs_1605_ = lean_ctor_get(v_x_1575_, 4);
lean_inc_ref(v_rhs_1605_);
lean_dec_ref_known(v_x_1575_, 5);
v___x_1606_ = lean_apply_6(v_h__6_1581_, v_w_1574_, v_l_1602_, v_r_1603_, v_lhs_1604_, v_rhs_1605_, lean_box(0));
return v___x_1606_;
}
case 6:
{
lean_object* v_w_1607_; lean_object* v_n_1608_; lean_object* v_expr_1609_; lean_object* v___x_1610_; 
lean_dec(v_h__10_1585_);
lean_dec(v_h__9_1584_);
lean_dec(v_h__8_1583_);
lean_dec(v_h__6_1581_);
lean_dec(v_h__5_1580_);
lean_dec(v_h__4_1579_);
lean_dec(v_h__3_1578_);
lean_dec(v_h__2_1577_);
lean_dec(v_h__1_1576_);
v_w_1607_ = lean_ctor_get(v_x_1575_, 0);
lean_inc(v_w_1607_);
v_n_1608_ = lean_ctor_get(v_x_1575_, 2);
lean_inc(v_n_1608_);
v_expr_1609_ = lean_ctor_get(v_x_1575_, 3);
lean_inc_ref(v_expr_1609_);
lean_dec_ref_known(v_x_1575_, 4);
v___x_1610_ = lean_apply_5(v_h__7_1582_, v_w_1574_, v_w_1607_, v_n_1608_, v_expr_1609_, lean_box(0));
return v___x_1610_;
}
case 7:
{
lean_object* v_n_1611_; lean_object* v_lhs_1612_; lean_object* v_rhs_1613_; lean_object* v___x_1614_; 
lean_dec(v_h__10_1585_);
lean_dec(v_h__9_1584_);
lean_dec(v_h__7_1582_);
lean_dec(v_h__6_1581_);
lean_dec(v_h__5_1580_);
lean_dec(v_h__4_1579_);
lean_dec(v_h__3_1578_);
lean_dec(v_h__2_1577_);
lean_dec(v_h__1_1576_);
v_n_1611_ = lean_ctor_get(v_x_1575_, 1);
lean_inc(v_n_1611_);
v_lhs_1612_ = lean_ctor_get(v_x_1575_, 2);
lean_inc_ref(v_lhs_1612_);
v_rhs_1613_ = lean_ctor_get(v_x_1575_, 3);
lean_inc_ref(v_rhs_1613_);
lean_dec_ref_known(v_x_1575_, 4);
v___x_1614_ = lean_apply_4(v_h__8_1583_, v_w_1574_, v_n_1611_, v_lhs_1612_, v_rhs_1613_);
return v___x_1614_;
}
case 8:
{
lean_object* v_n_1615_; lean_object* v_lhs_1616_; lean_object* v_rhs_1617_; lean_object* v___x_1618_; 
lean_dec(v_h__10_1585_);
lean_dec(v_h__8_1583_);
lean_dec(v_h__7_1582_);
lean_dec(v_h__6_1581_);
lean_dec(v_h__5_1580_);
lean_dec(v_h__4_1579_);
lean_dec(v_h__3_1578_);
lean_dec(v_h__2_1577_);
lean_dec(v_h__1_1576_);
v_n_1615_ = lean_ctor_get(v_x_1575_, 1);
lean_inc(v_n_1615_);
v_lhs_1616_ = lean_ctor_get(v_x_1575_, 2);
lean_inc_ref(v_lhs_1616_);
v_rhs_1617_ = lean_ctor_get(v_x_1575_, 3);
lean_inc_ref(v_rhs_1617_);
lean_dec_ref_known(v_x_1575_, 4);
v___x_1618_ = lean_apply_4(v_h__9_1584_, v_w_1574_, v_n_1615_, v_lhs_1616_, v_rhs_1617_);
return v___x_1618_;
}
default: 
{
lean_object* v_n_1619_; lean_object* v_lhs_1620_; lean_object* v_rhs_1621_; lean_object* v___x_1622_; 
lean_dec(v_h__9_1584_);
lean_dec(v_h__8_1583_);
lean_dec(v_h__7_1582_);
lean_dec(v_h__6_1581_);
lean_dec(v_h__5_1580_);
lean_dec(v_h__4_1579_);
lean_dec(v_h__3_1578_);
lean_dec(v_h__2_1577_);
lean_dec(v_h__1_1576_);
v_n_1619_ = lean_ctor_get(v_x_1575_, 1);
lean_inc(v_n_1619_);
v_lhs_1620_ = lean_ctor_get(v_x_1575_, 2);
lean_inc_ref(v_lhs_1620_);
v_rhs_1621_ = lean_ctor_get(v_x_1575_, 3);
lean_inc_ref(v_rhs_1621_);
lean_dec_ref_known(v_x_1575_, 4);
v___x_1622_ = lean_apply_4(v_h__10_1585_, v_w_1574_, v_n_1619_, v_lhs_1620_, v_rhs_1621_);
return v___x_1622_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorIdx___impl(uint8_t v_x_1623_){
_start:
{
lean_object* v___x_1624_; lean_object* v___x_1625_; 
v___x_1624_ = lean_box(v_x_1623_);
v___x_1625_ = lean_obj_tag_nat(v___x_1624_);
lean_dec(v___x_1624_);
return v___x_1625_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorIdx___impl___boxed(lean_object* v_x_1626_){
_start:
{
uint8_t v_x_4__boxed_1627_; lean_object* v_res_1628_; 
v_x_4__boxed_1627_ = lean_unbox(v_x_1626_);
v_res_1628_ = l_Std_Tactic_BVDecide_BVBinPred_ctorIdx___impl(v_x_4__boxed_1627_);
return v_res_1628_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorElim___redArg(lean_object* v_k_1629_){
_start:
{
lean_inc(v_k_1629_);
return v_k_1629_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorElim___redArg___boxed(lean_object* v_k_1630_){
_start:
{
lean_object* v_res_1631_; 
v_res_1631_ = l_Std_Tactic_BVDecide_BVBinPred_ctorElim___redArg(v_k_1630_);
lean_dec(v_k_1630_);
return v_res_1631_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorElim(lean_object* v_motive_1632_, lean_object* v_ctorIdx_1633_, uint8_t v_t_1634_, lean_object* v_h_1635_, lean_object* v_k_1636_){
_start:
{
lean_inc(v_k_1636_);
return v_k_1636_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorElim___boxed(lean_object* v_motive_1637_, lean_object* v_ctorIdx_1638_, lean_object* v_t_1639_, lean_object* v_h_1640_, lean_object* v_k_1641_){
_start:
{
uint8_t v_t_boxed_1642_; lean_object* v_res_1643_; 
v_t_boxed_1642_ = lean_unbox(v_t_1639_);
v_res_1643_ = l_Std_Tactic_BVDecide_BVBinPred_ctorElim(v_motive_1637_, v_ctorIdx_1638_, v_t_boxed_1642_, v_h_1640_, v_k_1641_);
lean_dec(v_k_1641_);
lean_dec(v_ctorIdx_1638_);
return v_res_1643_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eq_elim___redArg(lean_object* v_eq_1644_){
_start:
{
lean_inc(v_eq_1644_);
return v_eq_1644_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eq_elim___redArg___boxed(lean_object* v_eq_1645_){
_start:
{
lean_object* v_res_1646_; 
v_res_1646_ = l_Std_Tactic_BVDecide_BVBinPred_eq_elim___redArg(v_eq_1645_);
lean_dec(v_eq_1645_);
return v_res_1646_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eq_elim(lean_object* v_motive_1647_, uint8_t v_t_1648_, lean_object* v_h_1649_, lean_object* v_eq_1650_){
_start:
{
lean_inc(v_eq_1650_);
return v_eq_1650_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eq_elim___boxed(lean_object* v_motive_1651_, lean_object* v_t_1652_, lean_object* v_h_1653_, lean_object* v_eq_1654_){
_start:
{
uint8_t v_t_boxed_1655_; lean_object* v_res_1656_; 
v_t_boxed_1655_ = lean_unbox(v_t_1652_);
v_res_1656_ = l_Std_Tactic_BVDecide_BVBinPred_eq_elim(v_motive_1651_, v_t_boxed_1655_, v_h_1653_, v_eq_1654_);
lean_dec(v_eq_1654_);
return v_res_1656_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ult_elim___redArg(lean_object* v_ult_1657_){
_start:
{
lean_inc(v_ult_1657_);
return v_ult_1657_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ult_elim___redArg___boxed(lean_object* v_ult_1658_){
_start:
{
lean_object* v_res_1659_; 
v_res_1659_ = l_Std_Tactic_BVDecide_BVBinPred_ult_elim___redArg(v_ult_1658_);
lean_dec(v_ult_1658_);
return v_res_1659_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ult_elim(lean_object* v_motive_1660_, uint8_t v_t_1661_, lean_object* v_h_1662_, lean_object* v_ult_1663_){
_start:
{
lean_inc(v_ult_1663_);
return v_ult_1663_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ult_elim___boxed(lean_object* v_motive_1664_, lean_object* v_t_1665_, lean_object* v_h_1666_, lean_object* v_ult_1667_){
_start:
{
uint8_t v_t_boxed_1668_; lean_object* v_res_1669_; 
v_t_boxed_1668_ = lean_unbox(v_t_1665_);
v_res_1669_ = l_Std_Tactic_BVDecide_BVBinPred_ult_elim(v_motive_1664_, v_t_boxed_1668_, v_h_1666_, v_ult_1667_);
lean_dec(v_ult_1667_);
return v_res_1669_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVBinPred_ofNat(lean_object* v_n_1670_){
_start:
{
lean_object* v___x_1671_; uint8_t v___x_1672_; 
v___x_1671_ = lean_unsigned_to_nat(0u);
v___x_1672_ = lean_nat_dec_le(v_n_1670_, v___x_1671_);
if (v___x_1672_ == 0)
{
uint8_t v___x_1673_; 
v___x_1673_ = 1;
return v___x_1673_;
}
else
{
uint8_t v___x_1674_; 
v___x_1674_ = 0;
return v___x_1674_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ofNat___boxed(lean_object* v_n_1675_){
_start:
{
uint8_t v_res_1676_; lean_object* v_r_1677_; 
v_res_1676_ = l_Std_Tactic_BVDecide_BVBinPred_ofNat(v_n_1675_);
lean_dec(v_n_1675_);
v_r_1677_ = lean_box(v_res_1676_);
return v_r_1677_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVBinPred(uint8_t v_x_1678_, uint8_t v_y_1679_){
_start:
{
lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; uint8_t v___x_1684_; 
v___x_1680_ = lean_box(v_x_1678_);
v___x_1681_ = lean_obj_tag_nat(v___x_1680_);
lean_dec(v___x_1680_);
v___x_1682_ = lean_box(v_y_1679_);
v___x_1683_ = lean_obj_tag_nat(v___x_1682_);
lean_dec(v___x_1682_);
v___x_1684_ = lean_nat_dec_eq(v___x_1681_, v___x_1683_);
return v___x_1684_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVBinPred___boxed(lean_object* v_x_1685_, lean_object* v_y_1686_){
_start:
{
uint8_t v_x_23__boxed_1687_; uint8_t v_y_24__boxed_1688_; uint8_t v_res_1689_; lean_object* v_r_1690_; 
v_x_23__boxed_1687_ = lean_unbox(v_x_1685_);
v_y_24__boxed_1688_ = lean_unbox(v_y_1686_);
v_res_1689_ = l_Std_Tactic_BVDecide_instDecidableEqBVBinPred(v_x_23__boxed_1687_, v_y_24__boxed_1688_);
v_r_1690_ = lean_box(v_res_1689_);
return v_r_1690_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVBinPred_hash(uint8_t v_x_1691_){
_start:
{
if (v_x_1691_ == 0)
{
uint64_t v___x_1692_; 
v___x_1692_ = 0ULL;
return v___x_1692_;
}
else
{
uint64_t v___x_1693_; 
v___x_1693_ = 1ULL;
return v___x_1693_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVBinPred_hash___boxed(lean_object* v_x_1694_){
_start:
{
uint8_t v_x_28__boxed_1695_; uint64_t v_res_1696_; lean_object* v_r_1697_; 
v_x_28__boxed_1695_ = lean_unbox(v_x_1694_);
v_res_1696_ = l_Std_Tactic_BVDecide_instHashableBVBinPred_hash(v_x_28__boxed_1695_);
v_r_1697_ = lean_box_uint64(v_res_1696_);
return v_r_1697_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_toString(uint8_t v_x_1702_){
_start:
{
if (v_x_1702_ == 0)
{
lean_object* v___x_1703_; 
v___x_1703_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinPred_toString___closed__0));
return v___x_1703_;
}
else
{
lean_object* v___x_1704_; 
v___x_1704_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinPred_toString___closed__1));
return v___x_1704_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_toString___boxed(lean_object* v_x_1705_){
_start:
{
uint8_t v_x_22__boxed_1706_; lean_object* v_res_1707_; 
v_x_22__boxed_1706_ = lean_unbox(v_x_1705_);
v_res_1707_ = l_Std_Tactic_BVDecide_BVBinPred_toString(v_x_22__boxed_1706_);
return v_res_1707_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVBinPred_eval___redArg(uint8_t v_x_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_){
_start:
{
if (v_x_1710_ == 0)
{
uint8_t v___x_1713_; 
v___x_1713_ = lean_nat_dec_eq(v_a_1711_, v_a_1712_);
return v___x_1713_;
}
else
{
uint8_t v___x_1714_; 
v___x_1714_ = lean_nat_dec_lt(v_a_1711_, v_a_1712_);
return v___x_1714_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eval___redArg___boxed(lean_object* v_x_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_){
_start:
{
uint8_t v_x_70__boxed_1718_; uint8_t v_res_1719_; lean_object* v_r_1720_; 
v_x_70__boxed_1718_ = lean_unbox(v_x_1715_);
v_res_1719_ = l_Std_Tactic_BVDecide_BVBinPred_eval___redArg(v_x_70__boxed_1718_, v_a_1716_, v_a_1717_);
lean_dec(v_a_1717_);
lean_dec(v_a_1716_);
v_r_1720_ = lean_box(v_res_1719_);
return v_r_1720_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVBinPred_eval(lean_object* v_w_1721_, uint8_t v_x_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_){
_start:
{
uint8_t v___x_1725_; 
v___x_1725_ = l_Std_Tactic_BVDecide_BVBinPred_eval___redArg(v_x_1722_, v_a_1723_, v_a_1724_);
return v___x_1725_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eval___boxed(lean_object* v_w_1726_, lean_object* v_x_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_){
_start:
{
uint8_t v_x_83__boxed_1730_; uint8_t v_res_1731_; lean_object* v_r_1732_; 
v_x_83__boxed_1730_ = lean_unbox(v_x_1727_);
v_res_1731_ = l_Std_Tactic_BVDecide_BVBinPred_eval(v_w_1726_, v_x_83__boxed_1730_, v_a_1728_, v_a_1729_);
lean_dec(v_a_1729_);
lean_dec(v_a_1728_);
lean_dec(v_w_1726_);
v_r_1732_ = lean_box(v_res_1731_);
return v_r_1732_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorIdx___impl(lean_object* v_x_1733_){
_start:
{
lean_object* v___x_1734_; 
v___x_1734_ = lean_obj_tag_nat(v_x_1733_);
return v___x_1734_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorIdx___impl___boxed(lean_object* v_x_1735_){
_start:
{
lean_object* v_res_1736_; 
v_res_1736_ = l_Std_Tactic_BVDecide_BVPred_ctorIdx___impl(v_x_1735_);
lean_dec_ref(v_x_1735_);
return v_res_1736_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorElim___redArg(lean_object* v_t_1737_, lean_object* v_k_1738_){
_start:
{
if (lean_obj_tag(v_t_1737_) == 0)
{
lean_object* v_w_1739_; lean_object* v_lhs_1740_; uint8_t v_op_1741_; lean_object* v_rhs_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; 
v_w_1739_ = lean_ctor_get(v_t_1737_, 0);
lean_inc(v_w_1739_);
v_lhs_1740_ = lean_ctor_get(v_t_1737_, 1);
lean_inc_ref(v_lhs_1740_);
v_op_1741_ = lean_ctor_get_uint8(v_t_1737_, sizeof(void*)*3);
v_rhs_1742_ = lean_ctor_get(v_t_1737_, 2);
lean_inc_ref(v_rhs_1742_);
lean_dec_ref_known(v_t_1737_, 3);
v___x_1743_ = lean_box(v_op_1741_);
v___x_1744_ = lean_apply_4(v_k_1738_, v_w_1739_, v_lhs_1740_, v___x_1743_, v_rhs_1742_);
return v___x_1744_;
}
else
{
lean_object* v_w_1745_; lean_object* v_expr_1746_; lean_object* v_idx_1747_; lean_object* v___x_1748_; 
v_w_1745_ = lean_ctor_get(v_t_1737_, 0);
lean_inc(v_w_1745_);
v_expr_1746_ = lean_ctor_get(v_t_1737_, 1);
lean_inc_ref(v_expr_1746_);
v_idx_1747_ = lean_ctor_get(v_t_1737_, 2);
lean_inc(v_idx_1747_);
lean_dec_ref_known(v_t_1737_, 3);
v___x_1748_ = lean_apply_3(v_k_1738_, v_w_1745_, v_expr_1746_, v_idx_1747_);
return v___x_1748_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorElim(lean_object* v_motive_1749_, lean_object* v_ctorIdx_1750_, lean_object* v_t_1751_, lean_object* v_h_1752_, lean_object* v_k_1753_){
_start:
{
lean_object* v___x_1754_; 
v___x_1754_ = l_Std_Tactic_BVDecide_BVPred_ctorElim___redArg(v_t_1751_, v_k_1753_);
return v___x_1754_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorElim___boxed(lean_object* v_motive_1755_, lean_object* v_ctorIdx_1756_, lean_object* v_t_1757_, lean_object* v_h_1758_, lean_object* v_k_1759_){
_start:
{
lean_object* v_res_1760_; 
v_res_1760_ = l_Std_Tactic_BVDecide_BVPred_ctorElim(v_motive_1755_, v_ctorIdx_1756_, v_t_1757_, v_h_1758_, v_k_1759_);
lean_dec(v_ctorIdx_1756_);
return v_res_1760_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_bin_elim___redArg(lean_object* v_t_1761_, lean_object* v_bin_1762_){
_start:
{
lean_object* v___x_1763_; 
v___x_1763_ = l_Std_Tactic_BVDecide_BVPred_ctorElim___redArg(v_t_1761_, v_bin_1762_);
return v___x_1763_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_bin_elim(lean_object* v_motive_1764_, lean_object* v_t_1765_, lean_object* v_h_1766_, lean_object* v_bin_1767_){
_start:
{
lean_object* v___x_1768_; 
v___x_1768_ = l_Std_Tactic_BVDecide_BVPred_ctorElim___redArg(v_t_1765_, v_bin_1767_);
return v___x_1768_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_getLsbD_elim___redArg(lean_object* v_t_1769_, lean_object* v_getLsbD_1770_){
_start:
{
lean_object* v___x_1771_; 
v___x_1771_ = l_Std_Tactic_BVDecide_BVPred_ctorElim___redArg(v_t_1769_, v_getLsbD_1770_);
return v___x_1771_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_getLsbD_elim(lean_object* v_motive_1772_, lean_object* v_t_1773_, lean_object* v_h_1774_, lean_object* v_getLsbD_1775_){
_start:
{
lean_object* v___x_1776_; 
v___x_1776_ = l_Std_Tactic_BVDecide_BVPred_ctorElim___redArg(v_t_1773_, v_getLsbD_1775_);
return v___x_1776_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVPred_decEq(lean_object* v_x_1777_, lean_object* v_x_1778_){
_start:
{
if (lean_obj_tag(v_x_1777_) == 0)
{
if (lean_obj_tag(v_x_1778_) == 0)
{
lean_object* v_w_1779_; lean_object* v_lhs_1780_; uint8_t v_op_1781_; lean_object* v_rhs_1782_; lean_object* v_w_1783_; lean_object* v_lhs_1784_; uint8_t v_op_1785_; lean_object* v_rhs_1786_; uint8_t v___x_1787_; 
v_w_1779_ = lean_ctor_get(v_x_1777_, 0);
v_lhs_1780_ = lean_ctor_get(v_x_1777_, 1);
v_op_1781_ = lean_ctor_get_uint8(v_x_1777_, sizeof(void*)*3);
v_rhs_1782_ = lean_ctor_get(v_x_1777_, 2);
v_w_1783_ = lean_ctor_get(v_x_1778_, 0);
v_lhs_1784_ = lean_ctor_get(v_x_1778_, 1);
v_op_1785_ = lean_ctor_get_uint8(v_x_1778_, sizeof(void*)*3);
v_rhs_1786_ = lean_ctor_get(v_x_1778_, 2);
v___x_1787_ = lean_nat_dec_eq(v_w_1779_, v_w_1783_);
if (v___x_1787_ == 0)
{
return v___x_1787_;
}
else
{
uint8_t v___x_1788_; 
v___x_1788_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_lhs_1780_, v_lhs_1784_);
if (v___x_1788_ == 0)
{
return v___x_1788_;
}
else
{
lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; uint8_t v___x_1793_; 
v___x_1789_ = lean_box(v_op_1781_);
v___x_1790_ = lean_obj_tag_nat(v___x_1789_);
lean_dec(v___x_1789_);
v___x_1791_ = lean_box(v_op_1785_);
v___x_1792_ = lean_obj_tag_nat(v___x_1791_);
lean_dec(v___x_1791_);
v___x_1793_ = lean_nat_dec_eq(v___x_1790_, v___x_1792_);
if (v___x_1793_ == 0)
{
return v___x_1793_;
}
else
{
uint8_t v___x_1794_; 
v___x_1794_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_rhs_1782_, v_rhs_1786_);
return v___x_1794_;
}
}
}
}
else
{
uint8_t v___x_1795_; 
v___x_1795_ = 0;
return v___x_1795_;
}
}
else
{
if (lean_obj_tag(v_x_1778_) == 0)
{
uint8_t v___x_1796_; 
v___x_1796_ = 0;
return v___x_1796_;
}
else
{
lean_object* v_w_1797_; lean_object* v_expr_1798_; lean_object* v_idx_1799_; lean_object* v_w_1800_; lean_object* v_expr_1801_; lean_object* v_idx_1802_; uint8_t v___x_1803_; 
v_w_1797_ = lean_ctor_get(v_x_1777_, 0);
v_expr_1798_ = lean_ctor_get(v_x_1777_, 1);
v_idx_1799_ = lean_ctor_get(v_x_1777_, 2);
v_w_1800_ = lean_ctor_get(v_x_1778_, 0);
v_expr_1801_ = lean_ctor_get(v_x_1778_, 1);
v_idx_1802_ = lean_ctor_get(v_x_1778_, 2);
v___x_1803_ = lean_nat_dec_eq(v_w_1797_, v_w_1800_);
if (v___x_1803_ == 0)
{
return v___x_1803_;
}
else
{
uint8_t v___x_1804_; 
v___x_1804_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_expr_1798_, v_expr_1801_);
if (v___x_1804_ == 0)
{
return v___x_1804_;
}
else
{
uint8_t v___x_1805_; 
v___x_1805_ = lean_nat_dec_eq(v_idx_1799_, v_idx_1802_);
return v___x_1805_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVPred_decEq___boxed(lean_object* v_x_1806_, lean_object* v_x_1807_){
_start:
{
uint8_t v_res_1808_; lean_object* v_r_1809_; 
v_res_1808_ = l_Std_Tactic_BVDecide_instDecidableEqBVPred_decEq(v_x_1806_, v_x_1807_);
lean_dec_ref(v_x_1807_);
lean_dec_ref(v_x_1806_);
v_r_1809_ = lean_box(v_res_1808_);
return v_r_1809_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVPred(lean_object* v_x_1810_, lean_object* v_x_1811_){
_start:
{
uint8_t v___x_1812_; 
v___x_1812_ = l_Std_Tactic_BVDecide_instDecidableEqBVPred_decEq(v_x_1810_, v_x_1811_);
return v___x_1812_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVPred___boxed(lean_object* v_x_1813_, lean_object* v_x_1814_){
_start:
{
uint8_t v_res_1815_; lean_object* v_r_1816_; 
v_res_1815_ = l_Std_Tactic_BVDecide_instDecidableEqBVPred(v_x_1813_, v_x_1814_);
lean_dec_ref(v_x_1814_);
lean_dec_ref(v_x_1813_);
v_r_1816_ = lean_box(v_res_1815_);
return v_r_1816_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVPred_hash(lean_object* v_x_1817_){
_start:
{
if (lean_obj_tag(v_x_1817_) == 0)
{
lean_object* v_w_1818_; lean_object* v_lhs_1819_; uint8_t v_op_1820_; lean_object* v_rhs_1821_; uint64_t v___x_1822_; uint64_t v___x_1823_; uint64_t v___x_1824_; uint64_t v___y_1826_; 
v_w_1818_ = lean_ctor_get(v_x_1817_, 0);
v_lhs_1819_ = lean_ctor_get(v_x_1817_, 1);
v_op_1820_ = lean_ctor_get_uint8(v_x_1817_, sizeof(void*)*3);
v_rhs_1821_ = lean_ctor_get(v_x_1817_, 2);
v___x_1822_ = 0ULL;
v___x_1823_ = lean_uint64_of_nat(v_w_1818_);
v___x_1824_ = lean_uint64_mix_hash(v___x_1822_, v___x_1823_);
switch(lean_obj_tag(v_lhs_1819_))
{
case 0:
{
uint64_t v_hashCode_1842_; 
v_hashCode_1842_ = lean_ctor_get_uint64(v_lhs_1819_, sizeof(void*)*2);
v___y_1826_ = v_hashCode_1842_;
goto v___jp_1825_;
}
case 1:
{
uint64_t v_hashCode_1843_; 
v_hashCode_1843_ = lean_ctor_get_uint64(v_lhs_1819_, sizeof(void*)*2);
v___y_1826_ = v_hashCode_1843_;
goto v___jp_1825_;
}
case 3:
{
uint64_t v_hashCode_1844_; 
v_hashCode_1844_ = lean_ctor_get_uint64(v_lhs_1819_, sizeof(void*)*3);
v___y_1826_ = v_hashCode_1844_;
goto v___jp_1825_;
}
case 4:
{
uint64_t v_hashCode_1845_; 
v_hashCode_1845_ = lean_ctor_get_uint64(v_lhs_1819_, sizeof(void*)*3);
v___y_1826_ = v_hashCode_1845_;
goto v___jp_1825_;
}
case 5:
{
uint64_t v_hashCode_1846_; 
v_hashCode_1846_ = lean_ctor_get_uint64(v_lhs_1819_, sizeof(void*)*5);
v___y_1826_ = v_hashCode_1846_;
goto v___jp_1825_;
}
default: 
{
uint64_t v_hashCode_1847_; 
v_hashCode_1847_ = lean_ctor_get_uint64(v_lhs_1819_, sizeof(void*)*4);
v___y_1826_ = v_hashCode_1847_;
goto v___jp_1825_;
}
}
v___jp_1825_:
{
uint64_t v___x_1827_; uint64_t v___x_1828_; uint64_t v___x_1829_; 
v___x_1827_ = lean_uint64_mix_hash(v___x_1824_, v___y_1826_);
v___x_1828_ = l_Std_Tactic_BVDecide_instHashableBVBinPred_hash(v_op_1820_);
v___x_1829_ = lean_uint64_mix_hash(v___x_1827_, v___x_1828_);
switch(lean_obj_tag(v_rhs_1821_))
{
case 0:
{
uint64_t v_hashCode_1830_; uint64_t v___x_1831_; 
v_hashCode_1830_ = lean_ctor_get_uint64(v_rhs_1821_, sizeof(void*)*2);
v___x_1831_ = lean_uint64_mix_hash(v___x_1829_, v_hashCode_1830_);
return v___x_1831_;
}
case 1:
{
uint64_t v_hashCode_1832_; uint64_t v___x_1833_; 
v_hashCode_1832_ = lean_ctor_get_uint64(v_rhs_1821_, sizeof(void*)*2);
v___x_1833_ = lean_uint64_mix_hash(v___x_1829_, v_hashCode_1832_);
return v___x_1833_;
}
case 3:
{
uint64_t v_hashCode_1834_; uint64_t v___x_1835_; 
v_hashCode_1834_ = lean_ctor_get_uint64(v_rhs_1821_, sizeof(void*)*3);
v___x_1835_ = lean_uint64_mix_hash(v___x_1829_, v_hashCode_1834_);
return v___x_1835_;
}
case 4:
{
uint64_t v_hashCode_1836_; uint64_t v___x_1837_; 
v_hashCode_1836_ = lean_ctor_get_uint64(v_rhs_1821_, sizeof(void*)*3);
v___x_1837_ = lean_uint64_mix_hash(v___x_1829_, v_hashCode_1836_);
return v___x_1837_;
}
case 5:
{
uint64_t v_hashCode_1838_; uint64_t v___x_1839_; 
v_hashCode_1838_ = lean_ctor_get_uint64(v_rhs_1821_, sizeof(void*)*5);
v___x_1839_ = lean_uint64_mix_hash(v___x_1829_, v_hashCode_1838_);
return v___x_1839_;
}
default: 
{
uint64_t v_hashCode_1840_; uint64_t v___x_1841_; 
v_hashCode_1840_ = lean_ctor_get_uint64(v_rhs_1821_, sizeof(void*)*4);
v___x_1841_ = lean_uint64_mix_hash(v___x_1829_, v_hashCode_1840_);
return v___x_1841_;
}
}
}
}
else
{
lean_object* v_w_1848_; lean_object* v_expr_1849_; lean_object* v_idx_1850_; uint64_t v___x_1851_; uint64_t v___x_1852_; uint64_t v___x_1853_; uint64_t v___y_1855_; 
v_w_1848_ = lean_ctor_get(v_x_1817_, 0);
v_expr_1849_ = lean_ctor_get(v_x_1817_, 1);
v_idx_1850_ = lean_ctor_get(v_x_1817_, 2);
v___x_1851_ = 1ULL;
v___x_1852_ = lean_uint64_of_nat(v_w_1848_);
v___x_1853_ = lean_uint64_mix_hash(v___x_1851_, v___x_1852_);
switch(lean_obj_tag(v_expr_1849_))
{
case 0:
{
uint64_t v_hashCode_1859_; 
v_hashCode_1859_ = lean_ctor_get_uint64(v_expr_1849_, sizeof(void*)*2);
v___y_1855_ = v_hashCode_1859_;
goto v___jp_1854_;
}
case 1:
{
uint64_t v_hashCode_1860_; 
v_hashCode_1860_ = lean_ctor_get_uint64(v_expr_1849_, sizeof(void*)*2);
v___y_1855_ = v_hashCode_1860_;
goto v___jp_1854_;
}
case 3:
{
uint64_t v_hashCode_1861_; 
v_hashCode_1861_ = lean_ctor_get_uint64(v_expr_1849_, sizeof(void*)*3);
v___y_1855_ = v_hashCode_1861_;
goto v___jp_1854_;
}
case 4:
{
uint64_t v_hashCode_1862_; 
v_hashCode_1862_ = lean_ctor_get_uint64(v_expr_1849_, sizeof(void*)*3);
v___y_1855_ = v_hashCode_1862_;
goto v___jp_1854_;
}
case 5:
{
uint64_t v_hashCode_1863_; 
v_hashCode_1863_ = lean_ctor_get_uint64(v_expr_1849_, sizeof(void*)*5);
v___y_1855_ = v_hashCode_1863_;
goto v___jp_1854_;
}
default: 
{
uint64_t v_hashCode_1864_; 
v_hashCode_1864_ = lean_ctor_get_uint64(v_expr_1849_, sizeof(void*)*4);
v___y_1855_ = v_hashCode_1864_;
goto v___jp_1854_;
}
}
v___jp_1854_:
{
uint64_t v___x_1856_; uint64_t v___x_1857_; uint64_t v___x_1858_; 
v___x_1856_ = lean_uint64_mix_hash(v___x_1853_, v___y_1855_);
v___x_1857_ = lean_uint64_of_nat(v_idx_1850_);
v___x_1858_ = lean_uint64_mix_hash(v___x_1856_, v___x_1857_);
return v___x_1858_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVPred_hash___boxed(lean_object* v_x_1865_){
_start:
{
uint64_t v_res_1866_; lean_object* v_r_1867_; 
v_res_1866_ = l_Std_Tactic_BVDecide_instHashableBVPred_hash(v_x_1865_);
lean_dec_ref(v_x_1865_);
v_r_1867_ = lean_box_uint64(v_res_1866_);
return v_r_1867_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_toString(lean_object* v_x_1870_){
_start:
{
if (lean_obj_tag(v_x_1870_) == 0)
{
lean_object* v_w_1871_; lean_object* v_lhs_1872_; uint8_t v_op_1873_; lean_object* v_rhs_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; 
v_w_1871_ = lean_ctor_get(v_x_1870_, 0);
lean_inc(v_w_1871_);
v_lhs_1872_ = lean_ctor_get(v_x_1870_, 1);
lean_inc_ref(v_lhs_1872_);
v_op_1873_ = lean_ctor_get_uint8(v_x_1870_, sizeof(void*)*3);
v_rhs_1874_ = lean_ctor_get(v_x_1870_, 2);
lean_inc_ref(v_rhs_1874_);
lean_dec_ref_known(v_x_1870_, 3);
v___x_1875_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_1876_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1871_, v_lhs_1872_);
v___x_1877_ = lean_string_append(v___x_1875_, v___x_1876_);
lean_dec_ref(v___x_1876_);
v___x_1878_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__2));
v___x_1879_ = lean_string_append(v___x_1877_, v___x_1878_);
v___x_1880_ = l_Std_Tactic_BVDecide_BVBinPred_toString(v_op_1873_);
v___x_1881_ = lean_string_append(v___x_1879_, v___x_1880_);
lean_dec_ref(v___x_1880_);
v___x_1882_ = lean_string_append(v___x_1881_, v___x_1878_);
v___x_1883_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1871_, v_rhs_1874_);
lean_dec(v_w_1871_);
v___x_1884_ = lean_string_append(v___x_1882_, v___x_1883_);
lean_dec_ref(v___x_1883_);
v___x_1885_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1886_ = lean_string_append(v___x_1884_, v___x_1885_);
return v___x_1886_;
}
else
{
lean_object* v_w_1887_; lean_object* v_expr_1888_; lean_object* v_idx_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; 
v_w_1887_ = lean_ctor_get(v_x_1870_, 0);
lean_inc(v_w_1887_);
v_expr_1888_ = lean_ctor_get(v_x_1870_, 1);
lean_inc_ref(v_expr_1888_);
v_idx_1889_ = lean_ctor_get(v_x_1870_, 2);
lean_inc(v_idx_1889_);
lean_dec_ref_known(v_x_1870_, 3);
v___x_1890_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1887_, v_expr_1888_);
lean_dec(v_w_1887_);
v___x_1891_ = ((lean_object*)(l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__1));
v___x_1892_ = lean_string_append(v___x_1890_, v___x_1891_);
v___x_1893_ = l_Nat_reprFast(v_idx_1889_);
lean_dec(v_idx_1889_);
v___x_1894_ = lean_string_append(v___x_1892_, v___x_1893_);
lean_dec_ref(v___x_1893_);
v___x_1895_ = ((lean_object*)(l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__2));
v___x_1896_ = lean_string_append(v___x_1894_, v___x_1895_);
return v___x_1896_;
}
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVPred_eval(lean_object* v_assign_1899_, lean_object* v_x_1900_){
_start:
{
if (lean_obj_tag(v_x_1900_) == 0)
{
lean_object* v_w_1901_; lean_object* v_lhs_1902_; uint8_t v_op_1903_; lean_object* v_rhs_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; uint8_t v___x_1907_; 
v_w_1901_ = lean_ctor_get(v_x_1900_, 0);
lean_inc_n(v_w_1901_, 2);
v_lhs_1902_ = lean_ctor_get(v_x_1900_, 1);
lean_inc_ref(v_lhs_1902_);
v_op_1903_ = lean_ctor_get_uint8(v_x_1900_, sizeof(void*)*3);
v_rhs_1904_ = lean_ctor_get(v_x_1900_, 2);
lean_inc_ref(v_rhs_1904_);
lean_dec_ref_known(v_x_1900_, 3);
v___x_1905_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1901_, v_assign_1899_, v_lhs_1902_);
v___x_1906_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1901_, v_assign_1899_, v_rhs_1904_);
v___x_1907_ = l_Std_Tactic_BVDecide_BVBinPred_eval___redArg(v_op_1903_, v___x_1905_, v___x_1906_);
lean_dec(v___x_1906_);
lean_dec(v___x_1905_);
return v___x_1907_;
}
else
{
lean_object* v_w_1908_; lean_object* v_expr_1909_; lean_object* v_idx_1910_; lean_object* v___x_1911_; uint8_t v___x_1912_; 
v_w_1908_ = lean_ctor_get(v_x_1900_, 0);
lean_inc(v_w_1908_);
v_expr_1909_ = lean_ctor_get(v_x_1900_, 1);
lean_inc_ref(v_expr_1909_);
v_idx_1910_ = lean_ctor_get(v_x_1900_, 2);
lean_inc(v_idx_1910_);
lean_dec_ref_known(v_x_1900_, 3);
v___x_1911_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1908_, v_assign_1899_, v_expr_1909_);
v___x_1912_ = l_Nat_testBit(v___x_1911_, v_idx_1910_);
lean_dec(v_idx_1910_);
lean_dec(v___x_1911_);
return v___x_1912_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_eval___boxed(lean_object* v_assign_1913_, lean_object* v_x_1914_){
_start:
{
uint8_t v_res_1915_; lean_object* v_r_1916_; 
v_res_1915_ = l_Std_Tactic_BVDecide_BVPred_eval(v_assign_1913_, v_x_1914_);
lean_dec_ref(v_assign_1913_);
v_r_1916_ = lean_box(v_res_1915_);
return v_r_1916_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_eq(lean_object* v_w_1917_, lean_object* v_lhs_1918_, lean_object* v_rhs_1919_){
_start:
{
uint8_t v___x_1920_; lean_object* v___x_1921_; 
v___x_1920_ = 0;
v___x_1921_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1921_, 0, v_w_1917_);
lean_ctor_set(v___x_1921_, 1, v_lhs_1918_);
lean_ctor_set(v___x_1921_, 2, v_rhs_1919_);
lean_ctor_set_uint8(v___x_1921_, sizeof(void*)*3, v___x_1920_);
return v___x_1921_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ult(lean_object* v_w_1922_, lean_object* v_lhs_1923_, lean_object* v_rhs_1924_){
_start:
{
uint8_t v___x_1925_; lean_object* v___x_1926_; 
v___x_1925_ = 1;
v___x_1926_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1926_, 0, v_w_1922_);
lean_ctor_set(v___x_1926_, 1, v_lhs_1923_);
lean_ctor_set(v___x_1926_, 2, v_rhs_1924_);
lean_ctor_set_uint8(v___x_1926_, sizeof(void*)*3, v___x_1925_);
return v___x_1926_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorIdx___impl(uint8_t v_x_1927_){
_start:
{
lean_object* v___x_1928_; lean_object* v___x_1929_; 
v___x_1928_ = lean_box(v_x_1927_);
v___x_1929_ = lean_obj_tag_nat(v___x_1928_);
lean_dec(v___x_1928_);
return v___x_1929_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorIdx___impl___boxed(lean_object* v_x_1930_){
_start:
{
uint8_t v_x_4__boxed_1931_; lean_object* v_res_1932_; 
v_x_4__boxed_1931_ = lean_unbox(v_x_1930_);
v_res_1932_ = l_Std_Tactic_BVDecide_Gate_ctorIdx___impl(v_x_4__boxed_1931_);
return v_res_1932_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorElim___redArg(lean_object* v_k_1933_){
_start:
{
lean_inc(v_k_1933_);
return v_k_1933_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorElim___redArg___boxed(lean_object* v_k_1934_){
_start:
{
lean_object* v_res_1935_; 
v_res_1935_ = l_Std_Tactic_BVDecide_Gate_ctorElim___redArg(v_k_1934_);
lean_dec(v_k_1934_);
return v_res_1935_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorElim(lean_object* v_motive_1936_, lean_object* v_ctorIdx_1937_, uint8_t v_t_1938_, lean_object* v_h_1939_, lean_object* v_k_1940_){
_start:
{
lean_inc(v_k_1940_);
return v_k_1940_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorElim___boxed(lean_object* v_motive_1941_, lean_object* v_ctorIdx_1942_, lean_object* v_t_1943_, lean_object* v_h_1944_, lean_object* v_k_1945_){
_start:
{
uint8_t v_t_boxed_1946_; lean_object* v_res_1947_; 
v_t_boxed_1946_ = lean_unbox(v_t_1943_);
v_res_1947_ = l_Std_Tactic_BVDecide_Gate_ctorElim(v_motive_1941_, v_ctorIdx_1942_, v_t_boxed_1946_, v_h_1944_, v_k_1945_);
lean_dec(v_k_1945_);
lean_dec(v_ctorIdx_1942_);
return v_res_1947_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_and_elim___redArg(lean_object* v_and_1948_){
_start:
{
lean_inc(v_and_1948_);
return v_and_1948_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_and_elim___redArg___boxed(lean_object* v_and_1949_){
_start:
{
lean_object* v_res_1950_; 
v_res_1950_ = l_Std_Tactic_BVDecide_Gate_and_elim___redArg(v_and_1949_);
lean_dec(v_and_1949_);
return v_res_1950_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_and_elim(lean_object* v_motive_1951_, uint8_t v_t_1952_, lean_object* v_h_1953_, lean_object* v_and_1954_){
_start:
{
lean_inc(v_and_1954_);
return v_and_1954_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_and_elim___boxed(lean_object* v_motive_1955_, lean_object* v_t_1956_, lean_object* v_h_1957_, lean_object* v_and_1958_){
_start:
{
uint8_t v_t_boxed_1959_; lean_object* v_res_1960_; 
v_t_boxed_1959_ = lean_unbox(v_t_1956_);
v_res_1960_ = l_Std_Tactic_BVDecide_Gate_and_elim(v_motive_1955_, v_t_boxed_1959_, v_h_1957_, v_and_1958_);
lean_dec(v_and_1958_);
return v_res_1960_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_xor_elim___redArg(lean_object* v_xor_1961_){
_start:
{
lean_inc(v_xor_1961_);
return v_xor_1961_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_xor_elim___redArg___boxed(lean_object* v_xor_1962_){
_start:
{
lean_object* v_res_1963_; 
v_res_1963_ = l_Std_Tactic_BVDecide_Gate_xor_elim___redArg(v_xor_1962_);
lean_dec(v_xor_1962_);
return v_res_1963_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_xor_elim(lean_object* v_motive_1964_, uint8_t v_t_1965_, lean_object* v_h_1966_, lean_object* v_xor_1967_){
_start:
{
lean_inc(v_xor_1967_);
return v_xor_1967_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_xor_elim___boxed(lean_object* v_motive_1968_, lean_object* v_t_1969_, lean_object* v_h_1970_, lean_object* v_xor_1971_){
_start:
{
uint8_t v_t_boxed_1972_; lean_object* v_res_1973_; 
v_t_boxed_1972_ = lean_unbox(v_t_1969_);
v_res_1973_ = l_Std_Tactic_BVDecide_Gate_xor_elim(v_motive_1968_, v_t_boxed_1972_, v_h_1970_, v_xor_1971_);
lean_dec(v_xor_1971_);
return v_res_1973_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_beq_elim___redArg(lean_object* v_beq_1974_){
_start:
{
lean_inc(v_beq_1974_);
return v_beq_1974_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_beq_elim___redArg___boxed(lean_object* v_beq_1975_){
_start:
{
lean_object* v_res_1976_; 
v_res_1976_ = l_Std_Tactic_BVDecide_Gate_beq_elim___redArg(v_beq_1975_);
lean_dec(v_beq_1975_);
return v_res_1976_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_beq_elim(lean_object* v_motive_1977_, uint8_t v_t_1978_, lean_object* v_h_1979_, lean_object* v_beq_1980_){
_start:
{
lean_inc(v_beq_1980_);
return v_beq_1980_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_beq_elim___boxed(lean_object* v_motive_1981_, lean_object* v_t_1982_, lean_object* v_h_1983_, lean_object* v_beq_1984_){
_start:
{
uint8_t v_t_boxed_1985_; lean_object* v_res_1986_; 
v_t_boxed_1985_ = lean_unbox(v_t_1982_);
v_res_1986_ = l_Std_Tactic_BVDecide_Gate_beq_elim(v_motive_1981_, v_t_boxed_1985_, v_h_1983_, v_beq_1984_);
lean_dec(v_beq_1984_);
return v_res_1986_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_or_elim___redArg(lean_object* v_or_1987_){
_start:
{
lean_inc(v_or_1987_);
return v_or_1987_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_or_elim___redArg___boxed(lean_object* v_or_1988_){
_start:
{
lean_object* v_res_1989_; 
v_res_1989_ = l_Std_Tactic_BVDecide_Gate_or_elim___redArg(v_or_1988_);
lean_dec(v_or_1988_);
return v_res_1989_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_or_elim(lean_object* v_motive_1990_, uint8_t v_t_1991_, lean_object* v_h_1992_, lean_object* v_or_1993_){
_start:
{
lean_inc(v_or_1993_);
return v_or_1993_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_or_elim___boxed(lean_object* v_motive_1994_, lean_object* v_t_1995_, lean_object* v_h_1996_, lean_object* v_or_1997_){
_start:
{
uint8_t v_t_boxed_1998_; lean_object* v_res_1999_; 
v_t_boxed_1998_ = lean_unbox(v_t_1995_);
v_res_1999_ = l_Std_Tactic_BVDecide_Gate_or_elim(v_motive_1994_, v_t_boxed_1998_, v_h_1996_, v_or_1997_);
lean_dec(v_or_1997_);
return v_res_1999_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_Gate_ofNat(lean_object* v_n_2000_){
_start:
{
lean_object* v___x_2001_; uint8_t v___x_2002_; 
v___x_2001_ = lean_unsigned_to_nat(1u);
v___x_2002_ = lean_nat_dec_le(v_n_2000_, v___x_2001_);
if (v___x_2002_ == 0)
{
lean_object* v___x_2003_; uint8_t v___x_2004_; 
v___x_2003_ = lean_unsigned_to_nat(2u);
v___x_2004_ = lean_nat_dec_le(v_n_2000_, v___x_2003_);
if (v___x_2004_ == 0)
{
uint8_t v___x_2005_; 
v___x_2005_ = 3;
return v___x_2005_;
}
else
{
uint8_t v___x_2006_; 
v___x_2006_ = 2;
return v___x_2006_;
}
}
else
{
lean_object* v___x_2007_; uint8_t v___x_2008_; 
v___x_2007_ = lean_unsigned_to_nat(0u);
v___x_2008_ = lean_nat_dec_le(v_n_2000_, v___x_2007_);
if (v___x_2008_ == 0)
{
uint8_t v___x_2009_; 
v___x_2009_ = 1;
return v___x_2009_;
}
else
{
uint8_t v___x_2010_; 
v___x_2010_ = 0;
return v___x_2010_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ofNat___boxed(lean_object* v_n_2011_){
_start:
{
uint8_t v_res_2012_; lean_object* v_r_2013_; 
v_res_2012_ = l_Std_Tactic_BVDecide_Gate_ofNat(v_n_2011_);
lean_dec(v_n_2011_);
v_r_2013_ = lean_box(v_res_2012_);
return v_r_2013_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqGate(uint8_t v_x_2014_, uint8_t v_y_2015_){
_start:
{
lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; uint8_t v___x_2020_; 
v___x_2016_ = lean_box(v_x_2014_);
v___x_2017_ = lean_obj_tag_nat(v___x_2016_);
lean_dec(v___x_2016_);
v___x_2018_ = lean_box(v_y_2015_);
v___x_2019_ = lean_obj_tag_nat(v___x_2018_);
lean_dec(v___x_2018_);
v___x_2020_ = lean_nat_dec_eq(v___x_2017_, v___x_2019_);
return v___x_2020_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqGate___boxed(lean_object* v_x_2021_, lean_object* v_y_2022_){
_start:
{
uint8_t v_x_23__boxed_2023_; uint8_t v_y_24__boxed_2024_; uint8_t v_res_2025_; lean_object* v_r_2026_; 
v_x_23__boxed_2023_ = lean_unbox(v_x_2021_);
v_y_24__boxed_2024_ = lean_unbox(v_y_2022_);
v_res_2025_ = l_Std_Tactic_BVDecide_instDecidableEqGate(v_x_23__boxed_2023_, v_y_24__boxed_2024_);
v_r_2026_ = lean_box(v_res_2025_);
return v_r_2026_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableGate_hash(uint8_t v_x_2027_){
_start:
{
switch(v_x_2027_)
{
case 0:
{
uint64_t v___x_2028_; 
v___x_2028_ = 0ULL;
return v___x_2028_;
}
case 1:
{
uint64_t v___x_2029_; 
v___x_2029_ = 1ULL;
return v___x_2029_;
}
case 2:
{
uint64_t v___x_2030_; 
v___x_2030_ = 2ULL;
return v___x_2030_;
}
default: 
{
uint64_t v___x_2031_; 
v___x_2031_ = 3ULL;
return v___x_2031_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableGate_hash___boxed(lean_object* v_x_2032_){
_start:
{
uint8_t v_x_52__boxed_2033_; uint64_t v_res_2034_; lean_object* v_r_2035_; 
v_x_52__boxed_2033_ = lean_unbox(v_x_2032_);
v_res_2034_ = l_Std_Tactic_BVDecide_instHashableGate_hash(v_x_52__boxed_2033_);
v_r_2035_ = lean_box_uint64(v_res_2034_);
return v_r_2035_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_toString(uint8_t v_x_2039_){
_start:
{
switch(v_x_2039_)
{
case 0:
{
lean_object* v___x_2040_; 
v___x_2040_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__0));
return v___x_2040_;
}
case 1:
{
lean_object* v___x_2041_; 
v___x_2041_ = ((lean_object*)(l_Std_Tactic_BVDecide_Gate_toString___closed__0));
return v___x_2041_;
}
case 2:
{
lean_object* v___x_2042_; 
v___x_2042_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinPred_toString___closed__0));
return v___x_2042_;
}
default: 
{
lean_object* v___x_2043_; 
v___x_2043_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__1));
return v___x_2043_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_toString___boxed(lean_object* v_x_2044_){
_start:
{
uint8_t v_x_37__boxed_2045_; lean_object* v_res_2046_; 
v_x_37__boxed_2045_ = lean_unbox(v_x_2044_);
v_res_2046_ = l_Std_Tactic_BVDecide_Gate_toString(v_x_37__boxed_2045_);
return v_res_2046_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_Gate_eval(uint8_t v_x_2047_, uint8_t v_a_2048_, uint8_t v_a_2049_){
_start:
{
switch(v_x_2047_)
{
case 0:
{
if (v_a_2048_ == 0)
{
return v_a_2048_;
}
else
{
return v_a_2049_;
}
}
case 1:
{
if (v_a_2049_ == 0)
{
return v_a_2048_;
}
else
{
if (v_a_2048_ == 0)
{
return v_a_2049_;
}
else
{
uint8_t v___x_2050_; 
v___x_2050_ = 0;
return v___x_2050_;
}
}
}
case 2:
{
if (v_a_2049_ == 0)
{
if (v_a_2048_ == 0)
{
uint8_t v___x_2051_; 
v___x_2051_ = 1;
return v___x_2051_;
}
else
{
return v_a_2049_;
}
}
else
{
return v_a_2048_;
}
}
default: 
{
if (v_a_2048_ == 0)
{
return v_a_2049_;
}
else
{
return v_a_2048_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_eval___boxed(lean_object* v_x_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_){
_start:
{
uint8_t v_x_179__boxed_2055_; uint8_t v_a_180__boxed_2056_; uint8_t v_a_181__boxed_2057_; uint8_t v_res_2058_; lean_object* v_r_2059_; 
v_x_179__boxed_2055_ = lean_unbox(v_x_2052_);
v_a_180__boxed_2056_ = lean_unbox(v_a_2053_);
v_a_181__boxed_2057_ = lean_unbox(v_a_2054_);
v_res_2058_ = l_Std_Tactic_BVDecide_Gate_eval(v_x_179__boxed_2055_, v_a_180__boxed_2056_, v_a_181__boxed_2057_);
v_r_2059_ = lean_box(v_res_2058_);
return v_r_2059_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorIdx___impl(lean_object* v_x_2060_){
_start:
{
lean_object* v___x_2061_; 
v___x_2061_ = lean_obj_tag_nat(v_x_2060_);
return v___x_2061_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorIdx___impl___boxed(lean_object* v_x_2062_){
_start:
{
lean_object* v_res_2063_; 
v_res_2063_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorIdx___impl(v_x_2062_);
lean_dec_ref(v_x_2062_);
return v_res_2063_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(lean_object* v_t_2064_, lean_object* v_k_2065_){
_start:
{
switch(lean_obj_tag(v_t_2064_))
{
case 1:
{
uint8_t v_a_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; 
v_a_2066_ = lean_ctor_get_uint8(v_t_2064_, 0);
lean_dec_ref_known(v_t_2064_, 0);
v___x_2067_ = lean_box(v_a_2066_);
v___x_2068_ = lean_apply_1(v_k_2065_, v___x_2067_);
return v___x_2068_;
}
case 3:
{
uint8_t v_a_2069_; lean_object* v_a_2070_; lean_object* v_a_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; 
v_a_2069_ = lean_ctor_get_uint8(v_t_2064_, sizeof(void*)*2);
v_a_2070_ = lean_ctor_get(v_t_2064_, 0);
lean_inc_ref(v_a_2070_);
v_a_2071_ = lean_ctor_get(v_t_2064_, 1);
lean_inc_ref(v_a_2071_);
lean_dec_ref_known(v_t_2064_, 2);
v___x_2072_ = lean_box(v_a_2069_);
v___x_2073_ = lean_apply_3(v_k_2065_, v___x_2072_, v_a_2070_, v_a_2071_);
return v___x_2073_;
}
case 4:
{
lean_object* v_a_2074_; lean_object* v_a_2075_; lean_object* v_a_2076_; lean_object* v___x_2077_; 
v_a_2074_ = lean_ctor_get(v_t_2064_, 0);
lean_inc_ref(v_a_2074_);
v_a_2075_ = lean_ctor_get(v_t_2064_, 1);
lean_inc_ref(v_a_2075_);
v_a_2076_ = lean_ctor_get(v_t_2064_, 2);
lean_inc_ref(v_a_2076_);
lean_dec_ref_known(v_t_2064_, 3);
v___x_2077_ = lean_apply_3(v_k_2065_, v_a_2074_, v_a_2075_, v_a_2076_);
return v___x_2077_;
}
default: 
{
lean_object* v_a_2078_; lean_object* v___x_2079_; 
v_a_2078_ = lean_ctor_get(v_t_2064_, 0);
lean_inc_ref(v_a_2078_);
lean_dec_ref(v_t_2064_);
v___x_2079_ = lean_apply_1(v_k_2065_, v_a_2078_);
return v___x_2079_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim(lean_object* v_motive_2080_, lean_object* v_ctorIdx_2081_, lean_object* v_t_2082_, lean_object* v_h_2083_, lean_object* v_k_2084_){
_start:
{
lean_object* v___x_2085_; 
v___x_2085_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2082_, v_k_2084_);
return v___x_2085_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___boxed(lean_object* v_motive_2086_, lean_object* v_ctorIdx_2087_, lean_object* v_t_2088_, lean_object* v_h_2089_, lean_object* v_k_2090_){
_start:
{
lean_object* v_res_2091_; 
v_res_2091_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim(v_motive_2086_, v_ctorIdx_2087_, v_t_2088_, v_h_2089_, v_k_2090_);
lean_dec(v_ctorIdx_2087_);
return v_res_2091_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_literal_elim___redArg(lean_object* v_t_2092_, lean_object* v_literal_2093_){
_start:
{
lean_object* v___x_2094_; 
v___x_2094_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2092_, v_literal_2093_);
return v___x_2094_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_literal_elim(lean_object* v_motive_2095_, lean_object* v_t_2096_, lean_object* v_h_2097_, lean_object* v_literal_2098_){
_start:
{
lean_object* v___x_2099_; 
v___x_2099_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2096_, v_literal_2098_);
return v___x_2099_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_const_elim___redArg(lean_object* v_t_2100_, lean_object* v_const_2101_){
_start:
{
lean_object* v___x_2102_; 
v___x_2102_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2100_, v_const_2101_);
return v___x_2102_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_const_elim(lean_object* v_motive_2103_, lean_object* v_t_2104_, lean_object* v_h_2105_, lean_object* v_const_2106_){
_start:
{
lean_object* v___x_2107_; 
v___x_2107_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2104_, v_const_2106_);
return v___x_2107_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_not_elim___redArg(lean_object* v_t_2108_, lean_object* v_not_2109_){
_start:
{
lean_object* v___x_2110_; 
v___x_2110_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2108_, v_not_2109_);
return v___x_2110_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_not_elim(lean_object* v_motive_2111_, lean_object* v_t_2112_, lean_object* v_h_2113_, lean_object* v_not_2114_){
_start:
{
lean_object* v___x_2115_; 
v___x_2115_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2112_, v_not_2114_);
return v___x_2115_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_gate_elim___redArg(lean_object* v_t_2116_, lean_object* v_gate_2117_){
_start:
{
lean_object* v___x_2118_; 
v___x_2118_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2116_, v_gate_2117_);
return v___x_2118_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_gate_elim(lean_object* v_motive_2119_, lean_object* v_t_2120_, lean_object* v_h_2121_, lean_object* v_gate_2122_){
_start:
{
lean_object* v___x_2123_; 
v___x_2123_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2120_, v_gate_2122_);
return v___x_2123_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ite_elim___redArg(lean_object* v_t_2124_, lean_object* v_ite_2125_){
_start:
{
lean_object* v___x_2126_; 
v___x_2126_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2124_, v_ite_2125_);
return v___x_2126_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ite_elim(lean_object* v_motive_2127_, lean_object* v_t_2128_, lean_object* v_h_2129_, lean_object* v_ite_2130_){
_start:
{
lean_object* v___x_2131_; 
v___x_2131_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2128_, v_ite_2130_);
return v___x_2131_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_casesOn___override___redArg(lean_object* v_t_2132_, lean_object* v_literal_2133_, lean_object* v_const_2134_, lean_object* v_not_2135_, lean_object* v_gate_2136_, lean_object* v_ite_2137_){
_start:
{
switch(lean_obj_tag(v_t_2132_))
{
case 0:
{
lean_object* v_a_2138_; lean_object* v___x_2139_; 
lean_dec(v_ite_2137_);
lean_dec(v_gate_2136_);
lean_dec(v_not_2135_);
lean_dec(v_const_2134_);
v_a_2138_ = lean_ctor_get(v_t_2132_, 0);
lean_inc_ref(v_a_2138_);
lean_dec_ref_known(v_t_2132_, 1);
v___x_2139_ = lean_apply_1(v_literal_2133_, v_a_2138_);
return v___x_2139_;
}
case 1:
{
uint8_t v_a_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; 
lean_dec(v_ite_2137_);
lean_dec(v_gate_2136_);
lean_dec(v_not_2135_);
lean_dec(v_literal_2133_);
v_a_2140_ = lean_ctor_get_uint8(v_t_2132_, 8);
lean_dec_ref_known(v_t_2132_, 0);
v___x_2141_ = lean_box(v_a_2140_);
v___x_2142_ = lean_apply_1(v_const_2134_, v___x_2141_);
return v___x_2142_;
}
case 2:
{
lean_object* v_a_2143_; lean_object* v___x_2144_; 
lean_dec(v_ite_2137_);
lean_dec(v_gate_2136_);
lean_dec(v_const_2134_);
lean_dec(v_literal_2133_);
v_a_2143_ = lean_ctor_get(v_t_2132_, 0);
lean_inc_ref(v_a_2143_);
lean_dec_ref_known(v_t_2132_, 1);
v___x_2144_ = lean_apply_1(v_not_2135_, v_a_2143_);
return v___x_2144_;
}
case 3:
{
uint8_t v_a_2145_; lean_object* v_a_2146_; lean_object* v_a_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; 
lean_dec(v_ite_2137_);
lean_dec(v_not_2135_);
lean_dec(v_const_2134_);
lean_dec(v_literal_2133_);
v_a_2145_ = lean_ctor_get_uint8(v_t_2132_, sizeof(void*)*2 + 8);
v_a_2146_ = lean_ctor_get(v_t_2132_, 0);
lean_inc_ref(v_a_2146_);
v_a_2147_ = lean_ctor_get(v_t_2132_, 1);
lean_inc_ref(v_a_2147_);
lean_dec_ref_known(v_t_2132_, 2);
v___x_2148_ = lean_box(v_a_2145_);
v___x_2149_ = lean_apply_3(v_gate_2136_, v___x_2148_, v_a_2146_, v_a_2147_);
return v___x_2149_;
}
default: 
{
lean_object* v_a_2150_; lean_object* v_a_2151_; lean_object* v_a_2152_; lean_object* v___x_2153_; 
lean_dec(v_gate_2136_);
lean_dec(v_not_2135_);
lean_dec(v_const_2134_);
lean_dec(v_literal_2133_);
v_a_2150_ = lean_ctor_get(v_t_2132_, 0);
lean_inc_ref(v_a_2150_);
v_a_2151_ = lean_ctor_get(v_t_2132_, 1);
lean_inc_ref(v_a_2151_);
v_a_2152_ = lean_ctor_get(v_t_2132_, 2);
lean_inc_ref(v_a_2152_);
lean_dec_ref_known(v_t_2132_, 3);
v___x_2153_ = lean_apply_3(v_ite_2137_, v_a_2150_, v_a_2151_, v_a_2152_);
return v___x_2153_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_casesOn___override(lean_object* v_motive_2154_, lean_object* v_t_2155_, lean_object* v_literal_2156_, lean_object* v_const_2157_, lean_object* v_not_2158_, lean_object* v_gate_2159_, lean_object* v_ite_2160_){
_start:
{
switch(lean_obj_tag(v_t_2155_))
{
case 0:
{
lean_object* v_a_2161_; lean_object* v___x_2162_; 
lean_dec(v_ite_2160_);
lean_dec(v_gate_2159_);
lean_dec(v_not_2158_);
lean_dec(v_const_2157_);
v_a_2161_ = lean_ctor_get(v_t_2155_, 0);
lean_inc_ref(v_a_2161_);
lean_dec_ref_known(v_t_2155_, 1);
v___x_2162_ = lean_apply_1(v_literal_2156_, v_a_2161_);
return v___x_2162_;
}
case 1:
{
uint8_t v_a_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; 
lean_dec(v_ite_2160_);
lean_dec(v_gate_2159_);
lean_dec(v_not_2158_);
lean_dec(v_literal_2156_);
v_a_2163_ = lean_ctor_get_uint8(v_t_2155_, 8);
lean_dec_ref_known(v_t_2155_, 0);
v___x_2164_ = lean_box(v_a_2163_);
v___x_2165_ = lean_apply_1(v_const_2157_, v___x_2164_);
return v___x_2165_;
}
case 2:
{
lean_object* v_a_2166_; lean_object* v___x_2167_; 
lean_dec(v_ite_2160_);
lean_dec(v_gate_2159_);
lean_dec(v_const_2157_);
lean_dec(v_literal_2156_);
v_a_2166_ = lean_ctor_get(v_t_2155_, 0);
lean_inc_ref(v_a_2166_);
lean_dec_ref_known(v_t_2155_, 1);
v___x_2167_ = lean_apply_1(v_not_2158_, v_a_2166_);
return v___x_2167_;
}
case 3:
{
uint8_t v_a_2168_; lean_object* v_a_2169_; lean_object* v_a_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; 
lean_dec(v_ite_2160_);
lean_dec(v_not_2158_);
lean_dec(v_const_2157_);
lean_dec(v_literal_2156_);
v_a_2168_ = lean_ctor_get_uint8(v_t_2155_, sizeof(void*)*2 + 8);
v_a_2169_ = lean_ctor_get(v_t_2155_, 0);
lean_inc_ref(v_a_2169_);
v_a_2170_ = lean_ctor_get(v_t_2155_, 1);
lean_inc_ref(v_a_2170_);
lean_dec_ref_known(v_t_2155_, 2);
v___x_2171_ = lean_box(v_a_2168_);
v___x_2172_ = lean_apply_3(v_gate_2159_, v___x_2171_, v_a_2169_, v_a_2170_);
return v___x_2172_;
}
default: 
{
lean_object* v_a_2173_; lean_object* v_a_2174_; lean_object* v_a_2175_; lean_object* v___x_2176_; 
lean_dec(v_gate_2159_);
lean_dec(v_not_2158_);
lean_dec(v_const_2157_);
lean_dec(v_literal_2156_);
v_a_2173_ = lean_ctor_get(v_t_2155_, 0);
lean_inc_ref(v_a_2173_);
v_a_2174_ = lean_ctor_get(v_t_2155_, 1);
lean_inc_ref(v_a_2174_);
v_a_2175_ = lean_ctor_get(v_t_2155_, 2);
lean_inc_ref(v_a_2175_);
lean_dec_ref_known(v_t_2155_, 3);
v___x_2176_ = lean_apply_3(v_ite_2160_, v_a_2173_, v_a_2174_, v_a_2175_);
return v___x_2176_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_literal___override(lean_object* v_a_2177_){
_start:
{
uint64_t v___x_2178_; uint64_t v___x_2179_; uint64_t v___x_2180_; lean_object* v___x_2181_; 
v___x_2178_ = 5ULL;
v___x_2179_ = l_Std_Tactic_BVDecide_instHashableBVPred_hash(v_a_2177_);
v___x_2180_ = lean_uint64_mix_hash(v___x_2178_, v___x_2179_);
v___x_2181_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2181_, 0, v_a_2177_);
lean_ctor_set_uint64(v___x_2181_, sizeof(void*)*1, v___x_2180_);
return v___x_2181_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(uint8_t v_a_2182_){
_start:
{
uint64_t v___x_2183_; uint64_t v___y_2185_; 
v___x_2183_ = 7ULL;
if (v_a_2182_ == 0)
{
uint64_t v___x_2188_; 
v___x_2188_ = 13ULL;
v___y_2185_ = v___x_2188_;
goto v___jp_2184_;
}
else
{
uint64_t v___x_2189_; 
v___x_2189_ = 11ULL;
v___y_2185_ = v___x_2189_;
goto v___jp_2184_;
}
v___jp_2184_:
{
uint64_t v___x_2186_; lean_object* v___x_2187_; 
v___x_2186_ = lean_uint64_mix_hash(v___x_2183_, v___y_2185_);
v___x_2187_ = lean_alloc_ctor(1, 0, 9);
lean_ctor_set_uint64(v___x_2187_, 0, v___x_2186_);
lean_ctor_set_uint8(v___x_2187_, 8, v_a_2182_);
return v___x_2187_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_const___override___boxed(lean_object* v_a_2190_){
_start:
{
uint8_t v_a_179__boxed_2191_; lean_object* v_res_2192_; 
v_a_179__boxed_2191_ = lean_unbox(v_a_2190_);
v_res_2192_ = l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(v_a_179__boxed_2191_);
return v_res_2192_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_not___override(lean_object* v_a_2193_){
_start:
{
uint64_t v___x_2194_; uint64_t v___y_2196_; 
v___x_2194_ = 11ULL;
switch(lean_obj_tag(v_a_2193_))
{
case 1:
{
uint64_t v_hashCode_2199_; 
v_hashCode_2199_ = lean_ctor_get_uint64(v_a_2193_, 0);
v___y_2196_ = v_hashCode_2199_;
goto v___jp_2195_;
}
case 3:
{
uint64_t v_hashCode_2200_; 
v_hashCode_2200_ = lean_ctor_get_uint64(v_a_2193_, sizeof(void*)*2);
v___y_2196_ = v_hashCode_2200_;
goto v___jp_2195_;
}
case 4:
{
uint64_t v_hashCode_2201_; 
v_hashCode_2201_ = lean_ctor_get_uint64(v_a_2193_, sizeof(void*)*3);
v___y_2196_ = v_hashCode_2201_;
goto v___jp_2195_;
}
default: 
{
uint64_t v_hashCode_2202_; 
v_hashCode_2202_ = lean_ctor_get_uint64(v_a_2193_, sizeof(void*)*1);
v___y_2196_ = v_hashCode_2202_;
goto v___jp_2195_;
}
}
v___jp_2195_:
{
uint64_t v___x_2197_; lean_object* v___x_2198_; 
v___x_2197_ = lean_uint64_mix_hash(v___x_2194_, v___y_2196_);
v___x_2198_ = lean_alloc_ctor(2, 1, 8);
lean_ctor_set(v___x_2198_, 0, v_a_2193_);
lean_ctor_set_uint64(v___x_2198_, sizeof(void*)*1, v___x_2197_);
return v___x_2198_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(uint8_t v_a_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_){
_start:
{
uint64_t v___x_2206_; uint64_t v___x_2207_; uint64_t v___y_2209_; uint64_t v___y_2210_; uint64_t v___y_2216_; 
v___x_2206_ = 13ULL;
v___x_2207_ = l_Std_Tactic_BVDecide_instHashableGate_hash(v_a_2203_);
switch(lean_obj_tag(v_a_2204_))
{
case 1:
{
uint64_t v_hashCode_2221_; 
v_hashCode_2221_ = lean_ctor_get_uint64(v_a_2204_, 0);
v___y_2216_ = v_hashCode_2221_;
goto v___jp_2215_;
}
case 3:
{
uint64_t v_hashCode_2222_; 
v_hashCode_2222_ = lean_ctor_get_uint64(v_a_2204_, sizeof(void*)*2);
v___y_2216_ = v_hashCode_2222_;
goto v___jp_2215_;
}
case 4:
{
uint64_t v_hashCode_2223_; 
v_hashCode_2223_ = lean_ctor_get_uint64(v_a_2204_, sizeof(void*)*3);
v___y_2216_ = v_hashCode_2223_;
goto v___jp_2215_;
}
default: 
{
uint64_t v_hashCode_2224_; 
v_hashCode_2224_ = lean_ctor_get_uint64(v_a_2204_, sizeof(void*)*1);
v___y_2216_ = v_hashCode_2224_;
goto v___jp_2215_;
}
}
v___jp_2208_:
{
uint64_t v___x_2211_; uint64_t v___x_2212_; uint64_t v___x_2213_; lean_object* v___x_2214_; 
v___x_2211_ = lean_uint64_mix_hash(v___y_2209_, v___y_2210_);
v___x_2212_ = lean_uint64_mix_hash(v___x_2207_, v___x_2211_);
v___x_2213_ = lean_uint64_mix_hash(v___x_2206_, v___x_2212_);
v___x_2214_ = lean_alloc_ctor(3, 2, 9);
lean_ctor_set(v___x_2214_, 0, v_a_2204_);
lean_ctor_set(v___x_2214_, 1, v_a_2205_);
lean_ctor_set_uint64(v___x_2214_, sizeof(void*)*2, v___x_2213_);
lean_ctor_set_uint8(v___x_2214_, sizeof(void*)*2 + 8, v_a_2203_);
return v___x_2214_;
}
v___jp_2215_:
{
switch(lean_obj_tag(v_a_2205_))
{
case 1:
{
uint64_t v_hashCode_2217_; 
v_hashCode_2217_ = lean_ctor_get_uint64(v_a_2205_, 0);
v___y_2209_ = v___y_2216_;
v___y_2210_ = v_hashCode_2217_;
goto v___jp_2208_;
}
case 3:
{
uint64_t v_hashCode_2218_; 
v_hashCode_2218_ = lean_ctor_get_uint64(v_a_2205_, sizeof(void*)*2);
v___y_2209_ = v___y_2216_;
v___y_2210_ = v_hashCode_2218_;
goto v___jp_2208_;
}
case 4:
{
uint64_t v_hashCode_2219_; 
v_hashCode_2219_ = lean_ctor_get_uint64(v_a_2205_, sizeof(void*)*3);
v___y_2209_ = v___y_2216_;
v___y_2210_ = v_hashCode_2219_;
goto v___jp_2208_;
}
default: 
{
uint64_t v_hashCode_2220_; 
v_hashCode_2220_ = lean_ctor_get_uint64(v_a_2205_, sizeof(void*)*1);
v___y_2209_ = v___y_2216_;
v___y_2210_ = v_hashCode_2220_;
goto v___jp_2208_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override___boxed(lean_object* v_a_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_){
_start:
{
uint8_t v_a_217__boxed_2228_; lean_object* v_res_2229_; 
v_a_217__boxed_2228_ = lean_unbox(v_a_2225_);
v_res_2229_ = l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(v_a_217__boxed_2228_, v_a_2226_, v_a_2227_);
return v_res_2229_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ite___override(lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_){
_start:
{
uint64_t v___x_2233_; uint64_t v___y_2235_; uint64_t v___y_2236_; uint64_t v___y_2237_; uint64_t v___y_2243_; uint64_t v___y_2244_; uint64_t v___y_2250_; 
v___x_2233_ = 17ULL;
switch(lean_obj_tag(v_a_2230_))
{
case 1:
{
uint64_t v_hashCode_2255_; 
v_hashCode_2255_ = lean_ctor_get_uint64(v_a_2230_, 0);
v___y_2250_ = v_hashCode_2255_;
goto v___jp_2249_;
}
case 3:
{
uint64_t v_hashCode_2256_; 
v_hashCode_2256_ = lean_ctor_get_uint64(v_a_2230_, sizeof(void*)*2);
v___y_2250_ = v_hashCode_2256_;
goto v___jp_2249_;
}
case 4:
{
uint64_t v_hashCode_2257_; 
v_hashCode_2257_ = lean_ctor_get_uint64(v_a_2230_, sizeof(void*)*3);
v___y_2250_ = v_hashCode_2257_;
goto v___jp_2249_;
}
default: 
{
uint64_t v_hashCode_2258_; 
v_hashCode_2258_ = lean_ctor_get_uint64(v_a_2230_, sizeof(void*)*1);
v___y_2250_ = v_hashCode_2258_;
goto v___jp_2249_;
}
}
v___jp_2234_:
{
uint64_t v___x_2238_; uint64_t v___x_2239_; uint64_t v___x_2240_; lean_object* v___x_2241_; 
v___x_2238_ = lean_uint64_mix_hash(v___y_2236_, v___y_2237_);
v___x_2239_ = lean_uint64_mix_hash(v___y_2235_, v___x_2238_);
v___x_2240_ = lean_uint64_mix_hash(v___x_2233_, v___x_2239_);
v___x_2241_ = lean_alloc_ctor(4, 3, 8);
lean_ctor_set(v___x_2241_, 0, v_a_2230_);
lean_ctor_set(v___x_2241_, 1, v_a_2231_);
lean_ctor_set(v___x_2241_, 2, v_a_2232_);
lean_ctor_set_uint64(v___x_2241_, sizeof(void*)*3, v___x_2240_);
return v___x_2241_;
}
v___jp_2242_:
{
switch(lean_obj_tag(v_a_2232_))
{
case 1:
{
uint64_t v_hashCode_2245_; 
v_hashCode_2245_ = lean_ctor_get_uint64(v_a_2232_, 0);
v___y_2235_ = v___y_2243_;
v___y_2236_ = v___y_2244_;
v___y_2237_ = v_hashCode_2245_;
goto v___jp_2234_;
}
case 3:
{
uint64_t v_hashCode_2246_; 
v_hashCode_2246_ = lean_ctor_get_uint64(v_a_2232_, sizeof(void*)*2);
v___y_2235_ = v___y_2243_;
v___y_2236_ = v___y_2244_;
v___y_2237_ = v_hashCode_2246_;
goto v___jp_2234_;
}
case 4:
{
uint64_t v_hashCode_2247_; 
v_hashCode_2247_ = lean_ctor_get_uint64(v_a_2232_, sizeof(void*)*3);
v___y_2235_ = v___y_2243_;
v___y_2236_ = v___y_2244_;
v___y_2237_ = v_hashCode_2247_;
goto v___jp_2234_;
}
default: 
{
uint64_t v_hashCode_2248_; 
v_hashCode_2248_ = lean_ctor_get_uint64(v_a_2232_, sizeof(void*)*1);
v___y_2235_ = v___y_2243_;
v___y_2236_ = v___y_2244_;
v___y_2237_ = v_hashCode_2248_;
goto v___jp_2234_;
}
}
}
v___jp_2249_:
{
switch(lean_obj_tag(v_a_2231_))
{
case 1:
{
uint64_t v_hashCode_2251_; 
v_hashCode_2251_ = lean_ctor_get_uint64(v_a_2231_, 0);
v___y_2243_ = v___y_2250_;
v___y_2244_ = v_hashCode_2251_;
goto v___jp_2242_;
}
case 3:
{
uint64_t v_hashCode_2252_; 
v_hashCode_2252_ = lean_ctor_get_uint64(v_a_2231_, sizeof(void*)*2);
v___y_2243_ = v___y_2250_;
v___y_2244_ = v_hashCode_2252_;
goto v___jp_2242_;
}
case 4:
{
uint64_t v_hashCode_2253_; 
v_hashCode_2253_ = lean_ctor_get_uint64(v_a_2231_, sizeof(void*)*3);
v___y_2243_ = v___y_2250_;
v___y_2244_ = v_hashCode_2253_;
goto v___jp_2242_;
}
default: 
{
uint64_t v_hashCode_2254_; 
v_hashCode_2254_ = lean_ctor_get_uint64(v_a_2231_, sizeof(void*)*1);
v___y_2243_ = v___y_2250_;
v___y_2244_ = v_hashCode_2254_;
goto v___jp_2242_;
}
}
}
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVLogicalExpr_hashCode___override(lean_object* v_x_2259_){
_start:
{
switch(lean_obj_tag(v_x_2259_))
{
case 1:
{
uint64_t v_hashCode_2260_; 
v_hashCode_2260_ = lean_ctor_get_uint64(v_x_2259_, 0);
return v_hashCode_2260_;
}
case 3:
{
uint64_t v_hashCode_2261_; 
v_hashCode_2261_ = lean_ctor_get_uint64(v_x_2259_, sizeof(void*)*2);
return v_hashCode_2261_;
}
case 4:
{
uint64_t v_hashCode_2262_; 
v_hashCode_2262_ = lean_ctor_get_uint64(v_x_2259_, sizeof(void*)*3);
return v_hashCode_2262_;
}
default: 
{
uint64_t v_hashCode_2263_; 
v_hashCode_2263_ = lean_ctor_get_uint64(v_x_2259_, sizeof(void*)*1);
return v_hashCode_2263_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_hashCode___override___boxed(lean_object* v_x_2264_){
_start:
{
uint64_t v_res_2265_; lean_object* v_r_2266_; 
v_res_2265_ = l_Std_Tactic_BVDecide_BVLogicalExpr_hashCode___override(v_x_2264_);
lean_dec_ref(v_x_2264_);
v_r_2266_ = lean_box_uint64(v_res_2265_);
return v_r_2266_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0(void){
_start:
{
uint8_t v___x_2267_; lean_object* v___x_2268_; 
v___x_2267_ = 0;
v___x_2268_ = l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(v___x_2267_);
return v___x_2268_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default(void){
_start:
{
lean_object* v___x_2269_; 
v___x_2269_ = lean_obj_once(&l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0, &l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0_once, _init_l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0);
return v___x_2269_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr(void){
_start:
{
lean_object* v___x_2270_; 
v___x_2270_ = l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default;
return v___x_2270_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___lam__0(lean_object* v_expr_2271_){
_start:
{
switch(lean_obj_tag(v_expr_2271_))
{
case 1:
{
uint64_t v_hashCode_2272_; 
v_hashCode_2272_ = lean_ctor_get_uint64(v_expr_2271_, 0);
return v_hashCode_2272_;
}
case 3:
{
uint64_t v_hashCode_2273_; 
v_hashCode_2273_ = lean_ctor_get_uint64(v_expr_2271_, sizeof(void*)*2);
return v_hashCode_2273_;
}
case 4:
{
uint64_t v_hashCode_2274_; 
v_hashCode_2274_ = lean_ctor_get_uint64(v_expr_2271_, sizeof(void*)*3);
return v_hashCode_2274_;
}
default: 
{
uint64_t v_hashCode_2275_; 
v_hashCode_2275_ = lean_ctor_get_uint64(v_expr_2271_, sizeof(void*)*1);
return v_hashCode_2275_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___lam__0___boxed(lean_object* v_expr_2276_){
_start:
{
uint64_t v_res_2277_; lean_object* v_r_2278_; 
v_res_2277_ = l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___lam__0(v_expr_2276_);
lean_dec_ref(v_expr_2276_);
v_r_2278_ = lean_box_uint64(v_res_2277_);
return v_r_2278_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe___redArg(lean_object* v_a_2281_, lean_object* v_b_2282_, lean_object* v_k_2283_){
_start:
{
size_t v___x_2284_; size_t v___x_2285_; uint8_t v___x_2286_; 
v___x_2284_ = lean_ptr_addr(v_a_2281_);
v___x_2285_ = lean_ptr_addr(v_b_2282_);
v___x_2286_ = lean_usize_dec_eq(v___x_2284_, v___x_2285_);
if (v___x_2286_ == 0)
{
lean_object* v___x_2287_; lean_object* v___x_2288_; uint8_t v___x_2289_; 
v___x_2287_ = lean_box(0);
v___x_2288_ = lean_apply_1(v_k_2283_, v___x_2287_);
v___x_2289_ = lean_unbox(v___x_2288_);
return v___x_2289_;
}
else
{
lean_dec_ref(v_k_2283_);
return v___x_2286_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe___redArg___boxed(lean_object* v_a_2290_, lean_object* v_b_2291_, lean_object* v_k_2292_){
_start:
{
uint8_t v_res_2293_; lean_object* v_r_2294_; 
v_res_2293_ = l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe___redArg(v_a_2290_, v_b_2291_, v_k_2292_);
lean_dec_ref(v_b_2291_);
lean_dec_ref(v_a_2290_);
v_r_2294_ = lean_box(v_res_2293_);
return v_r_2294_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe(lean_object* v_a_2295_, lean_object* v_b_2296_, lean_object* v_k_2297_, lean_object* v_h_2298_){
_start:
{
size_t v___x_2299_; size_t v___x_2300_; uint8_t v___x_2301_; 
v___x_2299_ = lean_ptr_addr(v_a_2295_);
v___x_2300_ = lean_ptr_addr(v_b_2296_);
v___x_2301_ = lean_usize_dec_eq(v___x_2299_, v___x_2300_);
if (v___x_2301_ == 0)
{
lean_object* v___x_2302_; lean_object* v___x_2303_; uint8_t v___x_2304_; 
v___x_2302_ = lean_box(0);
v___x_2303_ = lean_apply_1(v_k_2297_, v___x_2302_);
v___x_2304_ = lean_unbox(v___x_2303_);
return v___x_2304_;
}
else
{
lean_dec_ref(v_k_2297_);
return v___x_2301_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe___boxed(lean_object* v_a_2305_, lean_object* v_b_2306_, lean_object* v_k_2307_, lean_object* v_h_2308_){
_start:
{
uint8_t v_res_2309_; lean_object* v_r_2310_; 
v_res_2309_ = l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe(v_a_2305_, v_b_2306_, v_k_2307_, v_h_2308_);
lean_dec_ref(v_b_2306_);
lean_dec_ref(v_a_2305_);
v_r_2310_ = lean_box(v_res_2309_);
return v_r_2310_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(lean_object* v_l_2311_, lean_object* v_r_2312_){
_start:
{
size_t v___x_2313_; size_t v___x_2314_; uint8_t v___x_2315_; uint64_t v___y_2317_; uint64_t v___y_2318_; uint64_t v___y_2352_; 
v___x_2313_ = lean_ptr_addr(v_l_2311_);
v___x_2314_ = lean_ptr_addr(v_r_2312_);
v___x_2315_ = lean_usize_dec_eq(v___x_2313_, v___x_2314_);
if (v___x_2315_ == 0)
{
switch(lean_obj_tag(v_l_2311_))
{
case 1:
{
uint64_t v_hashCode_2357_; 
v_hashCode_2357_ = lean_ctor_get_uint64(v_l_2311_, 0);
v___y_2352_ = v_hashCode_2357_;
goto v___jp_2351_;
}
case 3:
{
uint64_t v_hashCode_2358_; 
v_hashCode_2358_ = lean_ctor_get_uint64(v_l_2311_, sizeof(void*)*2);
v___y_2352_ = v_hashCode_2358_;
goto v___jp_2351_;
}
case 4:
{
uint64_t v_hashCode_2359_; 
v_hashCode_2359_ = lean_ctor_get_uint64(v_l_2311_, sizeof(void*)*3);
v___y_2352_ = v_hashCode_2359_;
goto v___jp_2351_;
}
default: 
{
uint64_t v_hashCode_2360_; 
v_hashCode_2360_ = lean_ctor_get_uint64(v_l_2311_, sizeof(void*)*1);
v___y_2352_ = v_hashCode_2360_;
goto v___jp_2351_;
}
}
}
else
{
return v___x_2315_;
}
v___jp_2316_:
{
uint8_t v___x_2319_; 
v___x_2319_ = lean_uint64_dec_eq(v___y_2317_, v___y_2318_);
if (v___x_2319_ == 0)
{
return v___x_2315_;
}
else
{
switch(lean_obj_tag(v_l_2311_))
{
case 0:
{
if (lean_obj_tag(v_r_2312_) == 0)
{
lean_object* v_a_2320_; lean_object* v_a_2321_; uint8_t v___x_2322_; 
v_a_2320_ = lean_ctor_get(v_l_2311_, 0);
v_a_2321_ = lean_ctor_get(v_r_2312_, 0);
v___x_2322_ = l_Std_Tactic_BVDecide_instDecidableEqBVPred_decEq(v_a_2320_, v_a_2321_);
return v___x_2322_;
}
else
{
return v___x_2315_;
}
}
case 1:
{
if (lean_obj_tag(v_r_2312_) == 1)
{
uint8_t v_a_2323_; 
v_a_2323_ = lean_ctor_get_uint8(v_r_2312_, 8);
if (v_a_2323_ == 0)
{
uint8_t v_a_2324_; 
v_a_2324_ = lean_ctor_get_uint8(v_l_2311_, 8);
if (v_a_2324_ == 0)
{
return v___x_2319_;
}
else
{
return v_a_2323_;
}
}
else
{
uint8_t v_a_2325_; 
v_a_2325_ = lean_ctor_get_uint8(v_l_2311_, 8);
return v_a_2325_;
}
}
else
{
return v___x_2315_;
}
}
case 2:
{
if (lean_obj_tag(v_r_2312_) == 2)
{
lean_object* v_a_2326_; lean_object* v_a_2327_; uint8_t v_decide_2328_; 
v_a_2326_ = lean_ctor_get(v_l_2311_, 0);
v_a_2327_ = lean_ctor_get(v_r_2312_, 0);
v_decide_2328_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_a_2326_, v_a_2327_);
if (v_decide_2328_ == 0)
{
return v___x_2315_;
}
else
{
return v_decide_2328_;
}
}
else
{
return v___x_2315_;
}
}
case 3:
{
if (lean_obj_tag(v_r_2312_) == 3)
{
uint8_t v_a_2329_; lean_object* v_a_2330_; lean_object* v_a_2331_; uint8_t v_a_2332_; lean_object* v_a_2333_; lean_object* v_a_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; uint8_t v___x_2339_; 
v_a_2329_ = lean_ctor_get_uint8(v_l_2311_, sizeof(void*)*2 + 8);
v_a_2330_ = lean_ctor_get(v_l_2311_, 0);
v_a_2331_ = lean_ctor_get(v_l_2311_, 1);
v_a_2332_ = lean_ctor_get_uint8(v_r_2312_, sizeof(void*)*2 + 8);
v_a_2333_ = lean_ctor_get(v_r_2312_, 0);
v_a_2334_ = lean_ctor_get(v_r_2312_, 1);
v___x_2335_ = lean_box(v_a_2329_);
v___x_2336_ = lean_obj_tag_nat(v___x_2335_);
lean_dec(v___x_2335_);
v___x_2337_ = lean_box(v_a_2332_);
v___x_2338_ = lean_obj_tag_nat(v___x_2337_);
lean_dec(v___x_2337_);
v___x_2339_ = lean_nat_dec_eq(v___x_2336_, v___x_2338_);
if (v___x_2339_ == 0)
{
return v___x_2339_;
}
else
{
uint8_t v_decide_2340_; 
v_decide_2340_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_a_2330_, v_a_2333_);
if (v_decide_2340_ == 0)
{
return v___x_2315_;
}
else
{
uint8_t v_decide_2341_; 
v_decide_2341_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_a_2331_, v_a_2334_);
if (v_decide_2341_ == 0)
{
return v___x_2315_;
}
else
{
return v___x_2339_;
}
}
}
}
else
{
return v___x_2315_;
}
}
default: 
{
if (lean_obj_tag(v_r_2312_) == 4)
{
lean_object* v_a_2342_; lean_object* v_a_2343_; lean_object* v_a_2344_; lean_object* v_a_2345_; lean_object* v_a_2346_; lean_object* v_a_2347_; uint8_t v_decide_2348_; 
v_a_2342_ = lean_ctor_get(v_l_2311_, 0);
v_a_2343_ = lean_ctor_get(v_l_2311_, 1);
v_a_2344_ = lean_ctor_get(v_l_2311_, 2);
v_a_2345_ = lean_ctor_get(v_r_2312_, 0);
v_a_2346_ = lean_ctor_get(v_r_2312_, 1);
v_a_2347_ = lean_ctor_get(v_r_2312_, 2);
v_decide_2348_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_a_2342_, v_a_2345_);
if (v_decide_2348_ == 0)
{
return v___x_2315_;
}
else
{
uint8_t v_decide_2349_; 
v_decide_2349_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_a_2343_, v_a_2346_);
if (v_decide_2349_ == 0)
{
return v___x_2315_;
}
else
{
uint8_t v_decide_2350_; 
v_decide_2350_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_a_2344_, v_a_2347_);
if (v_decide_2350_ == 0)
{
return v___x_2315_;
}
else
{
return v_decide_2350_;
}
}
}
}
else
{
return v___x_2315_;
}
}
}
}
}
v___jp_2351_:
{
switch(lean_obj_tag(v_r_2312_))
{
case 1:
{
uint64_t v_hashCode_2353_; 
v_hashCode_2353_ = lean_ctor_get_uint64(v_r_2312_, 0);
v___y_2317_ = v___y_2352_;
v___y_2318_ = v_hashCode_2353_;
goto v___jp_2316_;
}
case 3:
{
uint64_t v_hashCode_2354_; 
v_hashCode_2354_ = lean_ctor_get_uint64(v_r_2312_, sizeof(void*)*2);
v___y_2317_ = v___y_2352_;
v___y_2318_ = v_hashCode_2354_;
goto v___jp_2316_;
}
case 4:
{
uint64_t v_hashCode_2355_; 
v_hashCode_2355_ = lean_ctor_get_uint64(v_r_2312_, sizeof(void*)*3);
v___y_2317_ = v___y_2352_;
v___y_2318_ = v_hashCode_2355_;
goto v___jp_2316_;
}
default: 
{
uint64_t v_hashCode_2356_; 
v_hashCode_2356_ = lean_ctor_get_uint64(v_r_2312_, sizeof(void*)*1);
v___y_2317_ = v___y_2352_;
v___y_2318_ = v_hashCode_2356_;
goto v___jp_2316_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_decEq___boxed(lean_object* v_l_2361_, lean_object* v_r_2362_){
_start:
{
uint8_t v_res_2363_; lean_object* v_r_2364_; 
v_res_2363_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_l_2361_, v_r_2362_);
lean_dec_ref(v_r_2362_);
lean_dec_ref(v_l_2361_);
v_r_2364_ = lean_box(v_res_2363_);
return v_r_2364_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_toString(lean_object* v_x_2369_){
_start:
{
switch(lean_obj_tag(v_x_2369_))
{
case 0:
{
lean_object* v_a_2370_; lean_object* v___x_2371_; 
v_a_2370_ = lean_ctor_get(v_x_2369_, 0);
lean_inc_ref(v_a_2370_);
lean_dec_ref_known(v_x_2369_, 1);
v___x_2371_ = l_Std_Tactic_BVDecide_BVPred_toString(v_a_2370_);
return v___x_2371_;
}
case 1:
{
uint8_t v_a_2372_; 
v_a_2372_ = lean_ctor_get_uint8(v_x_2369_, 8);
lean_dec_ref_known(v_x_2369_, 0);
if (v_a_2372_ == 0)
{
lean_object* v___x_2373_; 
v___x_2373_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__0));
return v___x_2373_;
}
else
{
lean_object* v___x_2374_; 
v___x_2374_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__1));
return v___x_2374_;
}
}
case 2:
{
lean_object* v_a_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; 
v_a_2375_ = lean_ctor_get(v_x_2369_, 0);
lean_inc_ref(v_a_2375_);
lean_dec_ref_known(v_x_2369_, 1);
v___x_2376_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__2));
v___x_2377_ = l_Std_Tactic_BVDecide_BVLogicalExpr_toString(v_a_2375_);
v___x_2378_ = lean_string_append(v___x_2376_, v___x_2377_);
lean_dec_ref(v___x_2377_);
return v___x_2378_;
}
case 3:
{
uint8_t v_a_2379_; lean_object* v_a_2380_; lean_object* v_a_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; 
v_a_2379_ = lean_ctor_get_uint8(v_x_2369_, sizeof(void*)*2 + 8);
v_a_2380_ = lean_ctor_get(v_x_2369_, 0);
lean_inc_ref(v_a_2380_);
v_a_2381_ = lean_ctor_get(v_x_2369_, 1);
lean_inc_ref(v_a_2381_);
lean_dec_ref_known(v_x_2369_, 2);
v___x_2382_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_2383_ = l_Std_Tactic_BVDecide_BVLogicalExpr_toString(v_a_2380_);
v___x_2384_ = lean_string_append(v___x_2382_, v___x_2383_);
lean_dec_ref(v___x_2383_);
v___x_2385_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__2));
v___x_2386_ = lean_string_append(v___x_2384_, v___x_2385_);
v___x_2387_ = l_Std_Tactic_BVDecide_Gate_toString(v_a_2379_);
v___x_2388_ = lean_string_append(v___x_2386_, v___x_2387_);
lean_dec_ref(v___x_2387_);
v___x_2389_ = lean_string_append(v___x_2388_, v___x_2385_);
v___x_2390_ = l_Std_Tactic_BVDecide_BVLogicalExpr_toString(v_a_2381_);
v___x_2391_ = lean_string_append(v___x_2389_, v___x_2390_);
lean_dec_ref(v___x_2390_);
v___x_2392_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_2393_ = lean_string_append(v___x_2391_, v___x_2392_);
return v___x_2393_;
}
default: 
{
lean_object* v_a_2394_; lean_object* v_a_2395_; lean_object* v_a_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; 
v_a_2394_ = lean_ctor_get(v_x_2369_, 0);
lean_inc_ref(v_a_2394_);
v_a_2395_ = lean_ctor_get(v_x_2369_, 1);
lean_inc_ref(v_a_2395_);
v_a_2396_ = lean_ctor_get(v_x_2369_, 2);
lean_inc_ref(v_a_2396_);
lean_dec_ref_known(v_x_2369_, 3);
v___x_2397_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__3));
v___x_2398_ = l_Std_Tactic_BVDecide_BVLogicalExpr_toString(v_a_2394_);
v___x_2399_ = lean_string_append(v___x_2397_, v___x_2398_);
lean_dec_ref(v___x_2398_);
v___x_2400_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__2));
v___x_2401_ = lean_string_append(v___x_2399_, v___x_2400_);
v___x_2402_ = l_Std_Tactic_BVDecide_BVLogicalExpr_toString(v_a_2395_);
v___x_2403_ = lean_string_append(v___x_2401_, v___x_2402_);
lean_dec_ref(v___x_2402_);
v___x_2404_ = lean_string_append(v___x_2403_, v___x_2400_);
v___x_2405_ = l_Std_Tactic_BVDecide_BVLogicalExpr_toString(v_a_2396_);
v___x_2406_ = lean_string_append(v___x_2404_, v___x_2405_);
lean_dec_ref(v___x_2405_);
v___x_2407_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_2408_ = lean_string_append(v___x_2406_, v___x_2407_);
return v___x_2408_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVLogicalExpr_eval(lean_object* v_assign_2411_, lean_object* v_x_2412_){
_start:
{
switch(lean_obj_tag(v_x_2412_))
{
case 0:
{
lean_object* v_a_2413_; uint8_t v___x_2414_; 
v_a_2413_ = lean_ctor_get(v_x_2412_, 0);
lean_inc_ref(v_a_2413_);
lean_dec_ref_known(v_x_2412_, 1);
v___x_2414_ = l_Std_Tactic_BVDecide_BVPred_eval(v_assign_2411_, v_a_2413_);
return v___x_2414_;
}
case 1:
{
uint8_t v_a_2415_; 
v_a_2415_ = lean_ctor_get_uint8(v_x_2412_, 8);
lean_dec_ref_known(v_x_2412_, 0);
return v_a_2415_;
}
case 2:
{
lean_object* v_a_2416_; uint8_t v___x_2417_; 
v_a_2416_ = lean_ctor_get(v_x_2412_, 0);
lean_inc_ref(v_a_2416_);
lean_dec_ref_known(v_x_2412_, 1);
v___x_2417_ = l_Std_Tactic_BVDecide_BVLogicalExpr_eval(v_assign_2411_, v_a_2416_);
if (v___x_2417_ == 0)
{
uint8_t v___x_2418_; 
v___x_2418_ = 1;
return v___x_2418_;
}
else
{
uint8_t v___x_2419_; 
v___x_2419_ = 0;
return v___x_2419_;
}
}
case 3:
{
uint8_t v_a_2420_; lean_object* v_a_2421_; lean_object* v_a_2422_; uint8_t v___x_2423_; uint8_t v___x_2424_; uint8_t v___x_2425_; 
v_a_2420_ = lean_ctor_get_uint8(v_x_2412_, sizeof(void*)*2 + 8);
v_a_2421_ = lean_ctor_get(v_x_2412_, 0);
lean_inc_ref(v_a_2421_);
v_a_2422_ = lean_ctor_get(v_x_2412_, 1);
lean_inc_ref(v_a_2422_);
lean_dec_ref_known(v_x_2412_, 2);
v___x_2423_ = l_Std_Tactic_BVDecide_BVLogicalExpr_eval(v_assign_2411_, v_a_2421_);
v___x_2424_ = l_Std_Tactic_BVDecide_BVLogicalExpr_eval(v_assign_2411_, v_a_2422_);
v___x_2425_ = l_Std_Tactic_BVDecide_Gate_eval(v_a_2420_, v___x_2423_, v___x_2424_);
return v___x_2425_;
}
default: 
{
lean_object* v_a_2426_; lean_object* v_a_2427_; lean_object* v_a_2428_; uint8_t v___x_2429_; 
v_a_2426_ = lean_ctor_get(v_x_2412_, 0);
lean_inc_ref(v_a_2426_);
v_a_2427_ = lean_ctor_get(v_x_2412_, 1);
lean_inc_ref(v_a_2427_);
v_a_2428_ = lean_ctor_get(v_x_2412_, 2);
lean_inc_ref(v_a_2428_);
lean_dec_ref_known(v_x_2412_, 3);
v___x_2429_ = l_Std_Tactic_BVDecide_BVLogicalExpr_eval(v_assign_2411_, v_a_2426_);
if (v___x_2429_ == 0)
{
lean_dec_ref(v_a_2427_);
v_x_2412_ = v_a_2428_;
goto _start;
}
else
{
lean_dec_ref(v_a_2428_);
v_x_2412_ = v_a_2427_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_eval___boxed(lean_object* v_assign_2432_, lean_object* v_x_2433_){
_start:
{
uint8_t v_res_2434_; lean_object* v_r_2435_; 
v_res_2434_ = l_Std_Tactic_BVDecide_BVLogicalExpr_eval(v_assign_2432_, v_x_2433_);
lean_dec_ref(v_assign_2432_);
v_r_2435_ = lean_box(v_res_2434_);
return v_r_2435_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_Gate_toString_match__1_splitter___redArg(uint8_t v_x_2436_, lean_object* v_h__1_2437_, lean_object* v_h__2_2438_, lean_object* v_h__3_2439_, lean_object* v_h__4_2440_){
_start:
{
switch(v_x_2436_)
{
case 0:
{
lean_object* v___x_2441_; lean_object* v___x_2442_; 
lean_dec(v_h__4_2440_);
lean_dec(v_h__3_2439_);
lean_dec(v_h__2_2438_);
v___x_2441_ = lean_box(0);
v___x_2442_ = lean_apply_1(v_h__1_2437_, v___x_2441_);
return v___x_2442_;
}
case 1:
{
lean_object* v___x_2443_; lean_object* v___x_2444_; 
lean_dec(v_h__4_2440_);
lean_dec(v_h__3_2439_);
lean_dec(v_h__1_2437_);
v___x_2443_ = lean_box(0);
v___x_2444_ = lean_apply_1(v_h__2_2438_, v___x_2443_);
return v___x_2444_;
}
case 2:
{
lean_object* v___x_2445_; lean_object* v___x_2446_; 
lean_dec(v_h__4_2440_);
lean_dec(v_h__2_2438_);
lean_dec(v_h__1_2437_);
v___x_2445_ = lean_box(0);
v___x_2446_ = lean_apply_1(v_h__3_2439_, v___x_2445_);
return v___x_2446_;
}
default: 
{
lean_object* v___x_2447_; lean_object* v___x_2448_; 
lean_dec(v_h__3_2439_);
lean_dec(v_h__2_2438_);
lean_dec(v_h__1_2437_);
v___x_2447_ = lean_box(0);
v___x_2448_ = lean_apply_1(v_h__4_2440_, v___x_2447_);
return v___x_2448_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_Gate_toString_match__1_splitter___redArg___boxed(lean_object* v_x_2449_, lean_object* v_h__1_2450_, lean_object* v_h__2_2451_, lean_object* v_h__3_2452_, lean_object* v_h__4_2453_){
_start:
{
uint8_t v_x_42__boxed_2454_; lean_object* v_res_2455_; 
v_x_42__boxed_2454_ = lean_unbox(v_x_2449_);
v_res_2455_ = l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_Gate_toString_match__1_splitter___redArg(v_x_42__boxed_2454_, v_h__1_2450_, v_h__2_2451_, v_h__3_2452_, v_h__4_2453_);
return v_res_2455_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_Gate_toString_match__1_splitter(lean_object* v_motive_2456_, uint8_t v_x_2457_, lean_object* v_h__1_2458_, lean_object* v_h__2_2459_, lean_object* v_h__3_2460_, lean_object* v_h__4_2461_){
_start:
{
switch(v_x_2457_)
{
case 0:
{
lean_object* v___x_2462_; lean_object* v___x_2463_; 
lean_dec(v_h__4_2461_);
lean_dec(v_h__3_2460_);
lean_dec(v_h__2_2459_);
v___x_2462_ = lean_box(0);
v___x_2463_ = lean_apply_1(v_h__1_2458_, v___x_2462_);
return v___x_2463_;
}
case 1:
{
lean_object* v___x_2464_; lean_object* v___x_2465_; 
lean_dec(v_h__4_2461_);
lean_dec(v_h__3_2460_);
lean_dec(v_h__1_2458_);
v___x_2464_ = lean_box(0);
v___x_2465_ = lean_apply_1(v_h__2_2459_, v___x_2464_);
return v___x_2465_;
}
case 2:
{
lean_object* v___x_2466_; lean_object* v___x_2467_; 
lean_dec(v_h__4_2461_);
lean_dec(v_h__2_2459_);
lean_dec(v_h__1_2458_);
v___x_2466_ = lean_box(0);
v___x_2467_ = lean_apply_1(v_h__3_2460_, v___x_2466_);
return v___x_2467_;
}
default: 
{
lean_object* v___x_2468_; lean_object* v___x_2469_; 
lean_dec(v_h__3_2460_);
lean_dec(v_h__2_2459_);
lean_dec(v_h__1_2458_);
v___x_2468_ = lean_box(0);
v___x_2469_ = lean_apply_1(v_h__4_2461_, v___x_2468_);
return v___x_2469_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_Gate_toString_match__1_splitter___boxed(lean_object* v_motive_2470_, lean_object* v_x_2471_, lean_object* v_h__1_2472_, lean_object* v_h__2_2473_, lean_object* v_h__3_2474_, lean_object* v_h__4_2475_){
_start:
{
uint8_t v_x_61__boxed_2476_; lean_object* v_res_2477_; 
v_x_61__boxed_2476_ = lean_unbox(v_x_2471_);
v_res_2477_ = l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_Gate_toString_match__1_splitter(v_motive_2470_, v_x_61__boxed_2476_, v_h__1_2472_, v_h__2_2473_, v_h__3_2474_, v_h__4_2475_);
return v_res_2477_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_BVLogicalExpr_false(void){
_start:
{
lean_object* v___x_2478_; 
v___x_2478_ = lean_obj_once(&l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0, &l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0_once, _init_l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0);
return v___x_2478_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_BVLogicalExpr_true___closed__0(void){
_start:
{
uint8_t v___x_2479_; lean_object* v___x_2480_; 
v___x_2479_ = 1;
v___x_2480_ = l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(v___x_2479_);
return v___x_2480_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_BVLogicalExpr_true(void){
_start:
{
lean_object* v___x_2481_; 
v___x_2481_ = lean_obj_once(&l_Std_Tactic_BVDecide_BVLogicalExpr_true___closed__0, &l_Std_Tactic_BVDecide_BVLogicalExpr_true___closed__0_once, _init_l_Std_Tactic_BVDecide_BVLogicalExpr_true___closed__0);
return v___x_2481_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_and(lean_object* v_lhs_2482_, lean_object* v_rhs_2483_){
_start:
{
uint8_t v___x_2484_; lean_object* v___x_2485_; 
v___x_2484_ = 0;
v___x_2485_ = l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(v___x_2484_, v_lhs_2482_, v_rhs_2483_);
return v___x_2485_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_xor(lean_object* v_lhs_2486_, lean_object* v_rhs_2487_){
_start:
{
uint8_t v___x_2488_; lean_object* v___x_2489_; 
v___x_2488_ = 1;
v___x_2489_ = l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(v___x_2488_, v_lhs_2486_, v_rhs_2487_);
return v___x_2489_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_beq(lean_object* v_lhs_2490_, lean_object* v_rhs_2491_){
_start:
{
uint8_t v___x_2492_; lean_object* v___x_2493_; 
v___x_2492_ = 2;
v___x_2493_ = l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(v___x_2492_, v_lhs_2490_, v_rhs_2491_);
return v___x_2493_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_or(lean_object* v_lhs_2494_, lean_object* v_rhs_2495_){
_start:
{
uint8_t v___x_2496_; lean_object* v___x_2497_; 
v___x_2496_ = 3;
v___x_2497_ = l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(v___x_2496_, v_lhs_2494_, v_rhs_2495_);
return v___x_2497_;
}
}
lean_object* runtime_initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_RArray(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_BitVec_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_RArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_BitVec_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default = _init_l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default();
lean_mark_persistent(l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default);
l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr = _init_l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr();
lean_mark_persistent(l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr);
l_Std_Tactic_BVDecide_BVLogicalExpr_false = _init_l_Std_Tactic_BVDecide_BVLogicalExpr_false();
lean_mark_persistent(l_Std_Tactic_BVDecide_BVLogicalExpr_false);
l_Std_Tactic_BVDecide_BVLogicalExpr_true = _init_l_Std_Tactic_BVDecide_BVLogicalExpr_true();
lean_mark_persistent(l_Std_Tactic_BVDecide_BVLogicalExpr_true);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* initialize_Init_Data_RArray(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* initialize_Init_Data_BitVec_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_RArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_BitVec_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
