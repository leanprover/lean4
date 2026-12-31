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
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_false;
static lean_once_cell_t l_Std_Tactic_BVDecide_BVLogicalExpr_true___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_true___closed__0;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_true;
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_and(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_xor(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_or(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVBit_hash(lean_object* v_t_1_){
_start:
{
lean_object* v_var_2_; lean_object* v_w_3_; lean_object* v_idx_4_; uint64_t v___x_5_; uint64_t v___x_6_; uint64_t v___x_7_; uint64_t v___x_8_; uint64_t v___x_9_; 
v_var_2_ = lean_ctor_get(v_t_1_, 0);
v_w_3_ = lean_ctor_get(v_t_1_, 1);
v_idx_4_ = lean_ctor_get(v_t_1_, 2);
v___x_5_ = lean_uint64_of_nat(v_var_2_);
v___x_6_ = lean_uint64_of_nat(v_w_3_);
v___x_7_ = lean_uint64_mix_hash(v___x_5_, v___x_6_);
v___x_8_ = lean_uint64_of_nat(v_idx_4_);
v___x_9_ = lean_uint64_mix_hash(v___x_7_, v___x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVBit_hash___boxed(lean_object* v_t_10_){
_start:
{
uint64_t v_res_11_; lean_object* v_r_12_; 
v_res_11_ = l_Std_Tactic_BVDecide_instHashableBVBit_hash(v_t_10_);
lean_dec_ref(v_t_10_);
v_r_12_ = lean_box_uint64(v_res_11_);
return v_r_12_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVBit_decEq(lean_object* v_x_15_, lean_object* v_x_16_){
_start:
{
lean_object* v_var_17_; lean_object* v_w_18_; lean_object* v_idx_19_; lean_object* v_var_20_; lean_object* v_w_21_; lean_object* v_idx_22_; uint8_t v___x_23_; 
v_var_17_ = lean_ctor_get(v_x_15_, 0);
v_w_18_ = lean_ctor_get(v_x_15_, 1);
v_idx_19_ = lean_ctor_get(v_x_15_, 2);
v_var_20_ = lean_ctor_get(v_x_16_, 0);
v_w_21_ = lean_ctor_get(v_x_16_, 1);
v_idx_22_ = lean_ctor_get(v_x_16_, 2);
v___x_23_ = lean_nat_dec_eq(v_var_17_, v_var_20_);
if (v___x_23_ == 0)
{
return v___x_23_;
}
else
{
uint8_t v___x_24_; 
v___x_24_ = lean_nat_dec_eq(v_w_18_, v_w_21_);
if (v___x_24_ == 0)
{
return v___x_24_;
}
else
{
uint8_t v___x_25_; 
v___x_25_ = lean_nat_dec_eq(v_idx_19_, v_idx_22_);
return v___x_25_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVBit_decEq___boxed(lean_object* v_x_26_, lean_object* v_x_27_){
_start:
{
uint8_t v_res_28_; lean_object* v_r_29_; 
v_res_28_ = l_Std_Tactic_BVDecide_instDecidableEqBVBit_decEq(v_x_26_, v_x_27_);
lean_dec_ref(v_x_27_);
lean_dec_ref(v_x_26_);
v_r_29_ = lean_box(v_res_28_);
return v_r_29_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVBit(lean_object* v_x_30_, lean_object* v_x_31_){
_start:
{
uint8_t v___x_32_; 
v___x_32_ = l_Std_Tactic_BVDecide_instDecidableEqBVBit_decEq(v_x_30_, v_x_31_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVBit___boxed(lean_object* v_x_33_, lean_object* v_x_34_){
_start:
{
uint8_t v_res_35_; lean_object* v_r_36_; 
v_res_35_ = l_Std_Tactic_BVDecide_instDecidableEqBVBit(v_x_33_, v_x_34_);
lean_dec_ref(v_x_34_);
lean_dec_ref(v_x_33_);
v_r_36_ = lean_box(v_res_35_);
return v_r_36_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Tactic_BVDecide_instReprBVBit_repr_spec__0(lean_object* v_a_37_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = lean_nat_to_int(v_a_37_);
return v___x_38_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_52_ = lean_unsigned_to_nat(7u);
v___x_53_ = lean_nat_to_int(v___x_52_);
return v___x_53_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_60_ = lean_unsigned_to_nat(5u);
v___x_61_ = lean_nat_to_int(v___x_60_);
return v___x_61_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__16(void){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_66_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__0));
v___x_67_ = lean_string_length(v___x_66_);
return v___x_67_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__17(void){
_start:
{
lean_object* v___x_68_; lean_object* v___x_69_; 
v___x_68_ = lean_obj_once(&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__16, &l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__16_once, _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__16);
v___x_69_ = lean_nat_to_int(v___x_68_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg(lean_object* v_x_74_){
_start:
{
lean_object* v_var_75_; lean_object* v_w_76_; lean_object* v_idx_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; uint8_t v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
v_var_75_ = lean_ctor_get(v_x_74_, 0);
v_w_76_ = lean_ctor_get(v_x_74_, 1);
v_idx_77_ = lean_ctor_get(v_x_74_, 2);
v___x_78_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__5));
v___x_79_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__6));
v___x_80_ = lean_obj_once(&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__7, &l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__7_once, _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__7);
v___x_81_ = l_Nat_reprFast(v_var_75_);
v___x_82_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
v___x_83_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_83_, 0, v___x_80_);
lean_ctor_set(v___x_83_, 1, v___x_82_);
v___x_84_ = 0;
v___x_85_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_85_, 0, v___x_83_);
lean_ctor_set_uint8(v___x_85_, sizeof(void*)*1, v___x_84_);
v___x_86_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_86_, 0, v___x_79_);
lean_ctor_set(v___x_86_, 1, v___x_85_);
v___x_87_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__9));
v___x_88_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_88_, 0, v___x_86_);
lean_ctor_set(v___x_88_, 1, v___x_87_);
v___x_89_ = lean_box(1);
v___x_90_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_90_, 0, v___x_88_);
lean_ctor_set(v___x_90_, 1, v___x_89_);
v___x_91_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__11));
v___x_92_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_92_, 0, v___x_90_);
lean_ctor_set(v___x_92_, 1, v___x_91_);
v___x_93_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_93_, 0, v___x_92_);
lean_ctor_set(v___x_93_, 1, v___x_78_);
v___x_94_ = lean_obj_once(&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__12, &l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__12_once, _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__12);
v___x_95_ = l_Nat_reprFast(v_w_76_);
v___x_96_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_96_, 0, v___x_95_);
v___x_97_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_97_, 0, v___x_94_);
lean_ctor_set(v___x_97_, 1, v___x_96_);
v___x_98_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_98_, 0, v___x_97_);
lean_ctor_set_uint8(v___x_98_, sizeof(void*)*1, v___x_84_);
v___x_99_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_93_);
lean_ctor_set(v___x_99_, 1, v___x_98_);
v___x_100_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_100_, 0, v___x_99_);
lean_ctor_set(v___x_100_, 1, v___x_87_);
v___x_101_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_101_, 0, v___x_100_);
lean_ctor_set(v___x_101_, 1, v___x_89_);
v___x_102_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__14));
v___x_103_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_103_, 0, v___x_101_);
lean_ctor_set(v___x_103_, 1, v___x_102_);
v___x_104_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_104_, 0, v___x_103_);
lean_ctor_set(v___x_104_, 1, v___x_78_);
v___x_105_ = l_Nat_reprFast(v_idx_77_);
v___x_106_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_106_, 0, v___x_105_);
v___x_107_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_107_, 0, v___x_80_);
lean_ctor_set(v___x_107_, 1, v___x_106_);
v___x_108_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_108_, 0, v___x_107_);
lean_ctor_set_uint8(v___x_108_, sizeof(void*)*1, v___x_84_);
v___x_109_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_109_, 0, v___x_104_);
lean_ctor_set(v___x_109_, 1, v___x_108_);
v___x_110_ = lean_obj_once(&l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__17, &l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__17_once, _init_l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__17);
v___x_111_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__18));
v___x_112_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_112_, 0, v___x_111_);
lean_ctor_set(v___x_112_, 1, v___x_109_);
v___x_113_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__19));
v___x_114_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_114_, 0, v___x_112_);
lean_ctor_set(v___x_114_, 1, v___x_113_);
v___x_115_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_115_, 0, v___x_110_);
lean_ctor_set(v___x_115_, 1, v___x_114_);
v___x_116_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_116_, 0, v___x_115_);
lean_ctor_set_uint8(v___x_116_, sizeof(void*)*1, v___x_84_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___boxed(lean_object* v_x_117_){
_start:
{
lean_object* v_res_118_; 
v_res_118_ = l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg(v_x_117_);
lean_dec_ref(v_x_117_);
return v_res_118_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr(lean_object* v_x_119_, lean_object* v_prec_120_){
_start:
{
lean_object* v___x_121_; 
v___x_121_ = l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg(v_x_119_);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instReprBVBit_repr___boxed(lean_object* v_x_122_, lean_object* v_prec_123_){
_start:
{
lean_object* v_res_124_; 
v_res_124_ = l_Std_Tactic_BVDecide_instReprBVBit_repr(v_x_122_, v_prec_123_);
lean_dec(v_prec_123_);
lean_dec_ref(v_x_122_);
return v_res_124_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instToStringBVBit___lam__0(lean_object* v_b_130_){
_start:
{
lean_object* v_var_131_; lean_object* v_idx_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v_var_131_ = lean_ctor_get(v_b_130_, 0);
v_idx_132_ = lean_ctor_get(v_b_130_, 2);
v___x_133_ = ((lean_object*)(l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__0));
v___x_134_ = l_Nat_reprFast(v_var_131_);
v___x_135_ = lean_string_append(v___x_133_, v___x_134_);
lean_dec_ref(v___x_134_);
v___x_136_ = ((lean_object*)(l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__1));
v___x_137_ = lean_string_append(v___x_135_, v___x_136_);
v___x_138_ = l_Nat_reprFast(v_idx_132_);
v___x_139_ = lean_string_append(v___x_137_, v___x_138_);
lean_dec_ref(v___x_138_);
v___x_140_ = ((lean_object*)(l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__2));
v___x_141_ = lean_string_append(v___x_139_, v___x_140_);
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___boxed(lean_object* v_b_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = l_Std_Tactic_BVDecide_instToStringBVBit___lam__0(v_b_142_);
lean_dec_ref(v_b_142_);
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorIdx___impl(uint8_t v_x_150_){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_151_ = lean_box(v_x_150_);
v___x_152_ = lean_obj_tag_nat(v___x_151_);
lean_dec(v___x_151_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorIdx___impl___boxed(lean_object* v_x_153_){
_start:
{
uint8_t v_x_4__boxed_154_; lean_object* v_res_155_; 
v_x_4__boxed_154_ = lean_unbox(v_x_153_);
v_res_155_ = l_Std_Tactic_BVDecide_BVBinOp_ctorIdx___impl(v_x_4__boxed_154_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorElim___redArg(lean_object* v_k_156_){
_start:
{
lean_inc(v_k_156_);
return v_k_156_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorElim___redArg___boxed(lean_object* v_k_157_){
_start:
{
lean_object* v_res_158_; 
v_res_158_ = l_Std_Tactic_BVDecide_BVBinOp_ctorElim___redArg(v_k_157_);
lean_dec(v_k_157_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorElim(lean_object* v_motive_159_, lean_object* v_ctorIdx_160_, uint8_t v_t_161_, lean_object* v_h_162_, lean_object* v_k_163_){
_start:
{
lean_inc(v_k_163_);
return v_k_163_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ctorElim___boxed(lean_object* v_motive_164_, lean_object* v_ctorIdx_165_, lean_object* v_t_166_, lean_object* v_h_167_, lean_object* v_k_168_){
_start:
{
uint8_t v_t_boxed_169_; lean_object* v_res_170_; 
v_t_boxed_169_ = lean_unbox(v_t_166_);
v_res_170_ = l_Std_Tactic_BVDecide_BVBinOp_ctorElim(v_motive_164_, v_ctorIdx_165_, v_t_boxed_169_, v_h_167_, v_k_168_);
lean_dec(v_k_168_);
lean_dec(v_ctorIdx_165_);
return v_res_170_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_and_elim___redArg(lean_object* v_and_171_){
_start:
{
lean_inc(v_and_171_);
return v_and_171_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_and_elim___redArg___boxed(lean_object* v_and_172_){
_start:
{
lean_object* v_res_173_; 
v_res_173_ = l_Std_Tactic_BVDecide_BVBinOp_and_elim___redArg(v_and_172_);
lean_dec(v_and_172_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_and_elim(lean_object* v_motive_174_, uint8_t v_t_175_, lean_object* v_h_176_, lean_object* v_and_177_){
_start:
{
lean_inc(v_and_177_);
return v_and_177_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_and_elim___boxed(lean_object* v_motive_178_, lean_object* v_t_179_, lean_object* v_h_180_, lean_object* v_and_181_){
_start:
{
uint8_t v_t_boxed_182_; lean_object* v_res_183_; 
v_t_boxed_182_ = lean_unbox(v_t_179_);
v_res_183_ = l_Std_Tactic_BVDecide_BVBinOp_and_elim(v_motive_178_, v_t_boxed_182_, v_h_180_, v_and_181_);
lean_dec(v_and_181_);
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_or_elim___redArg(lean_object* v_or_184_){
_start:
{
lean_inc(v_or_184_);
return v_or_184_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_or_elim___redArg___boxed(lean_object* v_or_185_){
_start:
{
lean_object* v_res_186_; 
v_res_186_ = l_Std_Tactic_BVDecide_BVBinOp_or_elim___redArg(v_or_185_);
lean_dec(v_or_185_);
return v_res_186_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_or_elim(lean_object* v_motive_187_, uint8_t v_t_188_, lean_object* v_h_189_, lean_object* v_or_190_){
_start:
{
lean_inc(v_or_190_);
return v_or_190_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_or_elim___boxed(lean_object* v_motive_191_, lean_object* v_t_192_, lean_object* v_h_193_, lean_object* v_or_194_){
_start:
{
uint8_t v_t_boxed_195_; lean_object* v_res_196_; 
v_t_boxed_195_ = lean_unbox(v_t_192_);
v_res_196_ = l_Std_Tactic_BVDecide_BVBinOp_or_elim(v_motive_191_, v_t_boxed_195_, v_h_193_, v_or_194_);
lean_dec(v_or_194_);
return v_res_196_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_xor_elim___redArg(lean_object* v_xor_197_){
_start:
{
lean_inc(v_xor_197_);
return v_xor_197_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_xor_elim___redArg___boxed(lean_object* v_xor_198_){
_start:
{
lean_object* v_res_199_; 
v_res_199_ = l_Std_Tactic_BVDecide_BVBinOp_xor_elim___redArg(v_xor_198_);
lean_dec(v_xor_198_);
return v_res_199_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_xor_elim(lean_object* v_motive_200_, uint8_t v_t_201_, lean_object* v_h_202_, lean_object* v_xor_203_){
_start:
{
lean_inc(v_xor_203_);
return v_xor_203_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_xor_elim___boxed(lean_object* v_motive_204_, lean_object* v_t_205_, lean_object* v_h_206_, lean_object* v_xor_207_){
_start:
{
uint8_t v_t_boxed_208_; lean_object* v_res_209_; 
v_t_boxed_208_ = lean_unbox(v_t_205_);
v_res_209_ = l_Std_Tactic_BVDecide_BVBinOp_xor_elim(v_motive_204_, v_t_boxed_208_, v_h_206_, v_xor_207_);
lean_dec(v_xor_207_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_add_elim___redArg(lean_object* v_add_210_){
_start:
{
lean_inc(v_add_210_);
return v_add_210_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_add_elim___redArg___boxed(lean_object* v_add_211_){
_start:
{
lean_object* v_res_212_; 
v_res_212_ = l_Std_Tactic_BVDecide_BVBinOp_add_elim___redArg(v_add_211_);
lean_dec(v_add_211_);
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_add_elim(lean_object* v_motive_213_, uint8_t v_t_214_, lean_object* v_h_215_, lean_object* v_add_216_){
_start:
{
lean_inc(v_add_216_);
return v_add_216_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_add_elim___boxed(lean_object* v_motive_217_, lean_object* v_t_218_, lean_object* v_h_219_, lean_object* v_add_220_){
_start:
{
uint8_t v_t_boxed_221_; lean_object* v_res_222_; 
v_t_boxed_221_ = lean_unbox(v_t_218_);
v_res_222_ = l_Std_Tactic_BVDecide_BVBinOp_add_elim(v_motive_217_, v_t_boxed_221_, v_h_219_, v_add_220_);
lean_dec(v_add_220_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_mul_elim___redArg(lean_object* v_mul_223_){
_start:
{
lean_inc(v_mul_223_);
return v_mul_223_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_mul_elim___redArg___boxed(lean_object* v_mul_224_){
_start:
{
lean_object* v_res_225_; 
v_res_225_ = l_Std_Tactic_BVDecide_BVBinOp_mul_elim___redArg(v_mul_224_);
lean_dec(v_mul_224_);
return v_res_225_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_mul_elim(lean_object* v_motive_226_, uint8_t v_t_227_, lean_object* v_h_228_, lean_object* v_mul_229_){
_start:
{
lean_inc(v_mul_229_);
return v_mul_229_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_mul_elim___boxed(lean_object* v_motive_230_, lean_object* v_t_231_, lean_object* v_h_232_, lean_object* v_mul_233_){
_start:
{
uint8_t v_t_boxed_234_; lean_object* v_res_235_; 
v_t_boxed_234_ = lean_unbox(v_t_231_);
v_res_235_ = l_Std_Tactic_BVDecide_BVBinOp_mul_elim(v_motive_230_, v_t_boxed_234_, v_h_232_, v_mul_233_);
lean_dec(v_mul_233_);
return v_res_235_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_udiv_elim___redArg(lean_object* v_udiv_236_){
_start:
{
lean_inc(v_udiv_236_);
return v_udiv_236_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_udiv_elim___redArg___boxed(lean_object* v_udiv_237_){
_start:
{
lean_object* v_res_238_; 
v_res_238_ = l_Std_Tactic_BVDecide_BVBinOp_udiv_elim___redArg(v_udiv_237_);
lean_dec(v_udiv_237_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_udiv_elim(lean_object* v_motive_239_, uint8_t v_t_240_, lean_object* v_h_241_, lean_object* v_udiv_242_){
_start:
{
lean_inc(v_udiv_242_);
return v_udiv_242_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_udiv_elim___boxed(lean_object* v_motive_243_, lean_object* v_t_244_, lean_object* v_h_245_, lean_object* v_udiv_246_){
_start:
{
uint8_t v_t_boxed_247_; lean_object* v_res_248_; 
v_t_boxed_247_ = lean_unbox(v_t_244_);
v_res_248_ = l_Std_Tactic_BVDecide_BVBinOp_udiv_elim(v_motive_243_, v_t_boxed_247_, v_h_245_, v_udiv_246_);
lean_dec(v_udiv_246_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_umod_elim___redArg(lean_object* v_umod_249_){
_start:
{
lean_inc(v_umod_249_);
return v_umod_249_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_umod_elim___redArg___boxed(lean_object* v_umod_250_){
_start:
{
lean_object* v_res_251_; 
v_res_251_ = l_Std_Tactic_BVDecide_BVBinOp_umod_elim___redArg(v_umod_250_);
lean_dec(v_umod_250_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_umod_elim(lean_object* v_motive_252_, uint8_t v_t_253_, lean_object* v_h_254_, lean_object* v_umod_255_){
_start:
{
lean_inc(v_umod_255_);
return v_umod_255_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_umod_elim___boxed(lean_object* v_motive_256_, lean_object* v_t_257_, lean_object* v_h_258_, lean_object* v_umod_259_){
_start:
{
uint8_t v_t_boxed_260_; lean_object* v_res_261_; 
v_t_boxed_260_ = lean_unbox(v_t_257_);
v_res_261_ = l_Std_Tactic_BVDecide_BVBinOp_umod_elim(v_motive_256_, v_t_boxed_260_, v_h_258_, v_umod_259_);
lean_dec(v_umod_259_);
return v_res_261_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVBinOp_hash(uint8_t v_t_262_){
_start:
{
switch(v_t_262_)
{
case 0:
{
uint64_t v___x_263_; 
v___x_263_ = 0ULL;
return v___x_263_;
}
case 1:
{
uint64_t v___x_264_; 
v___x_264_ = 1ULL;
return v___x_264_;
}
case 2:
{
uint64_t v___x_265_; 
v___x_265_ = 2ULL;
return v___x_265_;
}
case 3:
{
uint64_t v___x_266_; 
v___x_266_ = 3ULL;
return v___x_266_;
}
case 4:
{
uint64_t v___x_267_; 
v___x_267_ = 4ULL;
return v___x_267_;
}
case 5:
{
uint64_t v___x_268_; 
v___x_268_ = 5ULL;
return v___x_268_;
}
case 6:
{
uint64_t v___x_269_; 
v___x_269_ = 6ULL;
return v___x_269_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVBinOp_hash___boxed(lean_object* v_t_270_){
_start:
{
uint8_t v_t_boxed_271_; uint64_t v_res_272_; lean_object* v_r_273_; 
v_t_boxed_271_ = lean_unbox(v_t_270_);
v_res_272_ = l_Std_Tactic_BVDecide_instHashableBVBinOp_hash(v_t_boxed_271_);
v_r_273_ = lean_box_uint64(v_res_272_);
return v_r_273_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVBinOp_ofNat(lean_object* v_n_276_){
_start:
{
lean_object* v___x_277_; uint8_t v___x_278_; 
v___x_277_ = lean_unsigned_to_nat(2u);
v___x_278_ = lean_nat_dec_le(v_n_276_, v___x_277_);
if (v___x_278_ == 0)
{
lean_object* v___x_279_; uint8_t v___x_280_; 
v___x_279_ = lean_unsigned_to_nat(4u);
v___x_280_ = lean_nat_dec_le(v_n_276_, v___x_279_);
if (v___x_280_ == 0)
{
lean_object* v___x_281_; uint8_t v___x_282_; 
v___x_281_ = lean_unsigned_to_nat(5u);
v___x_282_ = lean_nat_dec_le(v_n_276_, v___x_281_);
if (v___x_282_ == 0)
{
uint8_t v___x_283_; 
v___x_283_ = 6;
return v___x_283_;
}
else
{
uint8_t v___x_284_; 
v___x_284_ = 5;
return v___x_284_;
}
}
else
{
lean_object* v___x_285_; uint8_t v___x_286_; 
v___x_285_ = lean_unsigned_to_nat(3u);
v___x_286_ = lean_nat_dec_le(v_n_276_, v___x_285_);
if (v___x_286_ == 0)
{
uint8_t v___x_287_; 
v___x_287_ = 4;
return v___x_287_;
}
else
{
uint8_t v___x_288_; 
v___x_288_ = 3;
return v___x_288_;
}
}
}
else
{
lean_object* v___x_289_; uint8_t v___x_290_; 
v___x_289_ = lean_unsigned_to_nat(0u);
v___x_290_ = lean_nat_dec_le(v_n_276_, v___x_289_);
if (v___x_290_ == 0)
{
lean_object* v___x_291_; uint8_t v___x_292_; 
v___x_291_ = lean_unsigned_to_nat(1u);
v___x_292_ = lean_nat_dec_le(v_n_276_, v___x_291_);
if (v___x_292_ == 0)
{
uint8_t v___x_293_; 
v___x_293_ = 2;
return v___x_293_;
}
else
{
uint8_t v___x_294_; 
v___x_294_ = 1;
return v___x_294_;
}
}
else
{
uint8_t v___x_295_; 
v___x_295_ = 0;
return v___x_295_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_ofNat___boxed(lean_object* v_n_296_){
_start:
{
uint8_t v_res_297_; lean_object* v_r_298_; 
v_res_297_ = l_Std_Tactic_BVDecide_BVBinOp_ofNat(v_n_296_);
lean_dec(v_n_296_);
v_r_298_ = lean_box(v_res_297_);
return v_r_298_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVBinOp(uint8_t v_x_299_, uint8_t v_y_300_){
_start:
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_301_ = lean_box(v_x_299_);
v___x_302_ = lean_obj_tag_nat(v___x_301_);
lean_dec(v___x_301_);
v___x_303_ = lean_box(v_y_300_);
v___x_304_ = lean_obj_tag_nat(v___x_303_);
lean_dec(v___x_303_);
v___x_305_ = lean_nat_dec_eq(v___x_302_, v___x_304_);
return v___x_305_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVBinOp___boxed(lean_object* v_x_306_, lean_object* v_y_307_){
_start:
{
uint8_t v_x_23__boxed_308_; uint8_t v_y_24__boxed_309_; uint8_t v_res_310_; lean_object* v_r_311_; 
v_x_23__boxed_308_ = lean_unbox(v_x_306_);
v_y_24__boxed_309_ = lean_unbox(v_y_307_);
v_res_310_ = l_Std_Tactic_BVDecide_instDecidableEqBVBinOp(v_x_23__boxed_308_, v_y_24__boxed_309_);
v_r_311_ = lean_box(v_res_310_);
return v_r_311_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_toString(uint8_t v_x_319_){
_start:
{
switch(v_x_319_)
{
case 0:
{
lean_object* v___x_320_; 
v___x_320_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__0));
return v___x_320_;
}
case 1:
{
lean_object* v___x_321_; 
v___x_321_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__1));
return v___x_321_;
}
case 2:
{
lean_object* v___x_322_; 
v___x_322_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__2));
return v___x_322_;
}
case 3:
{
lean_object* v___x_323_; 
v___x_323_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__3));
return v___x_323_;
}
case 4:
{
lean_object* v___x_324_; 
v___x_324_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__4));
return v___x_324_;
}
case 5:
{
lean_object* v___x_325_; 
v___x_325_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__5));
return v___x_325_;
}
case 6:
{
lean_object* v___x_326_; 
v___x_326_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__6));
return v___x_326_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_toString___boxed(lean_object* v_x_327_){
_start:
{
uint8_t v_x_67__boxed_328_; lean_object* v_res_329_; 
v_x_67__boxed_328_ = lean_unbox(v_x_327_);
v_res_329_ = l_Std_Tactic_BVDecide_BVBinOp_toString(v_x_67__boxed_328_);
return v_res_329_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_eval(lean_object* v_w_332_, uint8_t v_x_333_, lean_object* v_a_334_, lean_object* v_a_335_){
_start:
{
switch(v_x_333_)
{
case 0:
{
lean_object* v___x_336_; 
v___x_336_ = lean_nat_land(v_a_334_, v_a_335_);
return v___x_336_;
}
case 1:
{
lean_object* v___x_337_; 
v___x_337_ = lean_nat_lor(v_a_334_, v_a_335_);
return v___x_337_;
}
case 2:
{
lean_object* v___x_338_; 
v___x_338_ = lean_nat_lxor(v_a_334_, v_a_335_);
return v___x_338_;
}
case 3:
{
lean_object* v___x_339_; 
v___x_339_ = l_BitVec_add(v_w_332_, v_a_334_, v_a_335_);
return v___x_339_;
}
case 4:
{
lean_object* v___x_340_; 
v___x_340_ = l_BitVec_mul(v_w_332_, v_a_334_, v_a_335_);
return v___x_340_;
}
case 5:
{
lean_object* v___x_341_; 
v___x_341_ = lean_nat_div(v_a_334_, v_a_335_);
return v___x_341_;
}
case 6:
{
lean_object* v___x_342_; 
v___x_342_ = lean_nat_mod(v_a_334_, v_a_335_);
return v___x_342_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinOp_eval___boxed(lean_object* v_w_343_, lean_object* v_x_344_, lean_object* v_a_345_, lean_object* v_a_346_){
_start:
{
uint8_t v_x_259__boxed_347_; lean_object* v_res_348_; 
v_x_259__boxed_347_ = lean_unbox(v_x_344_);
v_res_348_ = l_Std_Tactic_BVDecide_BVBinOp_eval(v_w_343_, v_x_259__boxed_347_, v_a_345_, v_a_346_);
lean_dec(v_a_346_);
lean_dec(v_a_345_);
lean_dec(v_w_343_);
return v_res_348_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorIdx___impl(lean_object* v_x_349_){
_start:
{
lean_object* v___x_350_; 
v___x_350_ = lean_obj_tag_nat(v_x_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorIdx___impl___boxed(lean_object* v_x_351_){
_start:
{
lean_object* v_res_352_; 
v_res_352_ = l_Std_Tactic_BVDecide_BVUnOp_ctorIdx___impl(v_x_351_);
lean_dec(v_x_351_);
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(lean_object* v_t_353_, lean_object* v_k_354_){
_start:
{
switch(lean_obj_tag(v_t_353_))
{
case 1:
{
lean_object* v_n_355_; lean_object* v___x_356_; 
v_n_355_ = lean_ctor_get(v_t_353_, 0);
lean_inc(v_n_355_);
lean_dec_ref_known(v_t_353_, 1);
v___x_356_ = lean_apply_1(v_k_354_, v_n_355_);
return v___x_356_;
}
case 2:
{
lean_object* v_n_357_; lean_object* v___x_358_; 
v_n_357_ = lean_ctor_get(v_t_353_, 0);
lean_inc(v_n_357_);
lean_dec_ref_known(v_t_353_, 1);
v___x_358_ = lean_apply_1(v_k_354_, v_n_357_);
return v___x_358_;
}
case 3:
{
lean_object* v_n_359_; lean_object* v___x_360_; 
v_n_359_ = lean_ctor_get(v_t_353_, 0);
lean_inc(v_n_359_);
lean_dec_ref_known(v_t_353_, 1);
v___x_360_ = lean_apply_1(v_k_354_, v_n_359_);
return v___x_360_;
}
default: 
{
lean_dec(v_t_353_);
return v_k_354_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorElim(lean_object* v_motive_361_, lean_object* v_ctorIdx_362_, lean_object* v_t_363_, lean_object* v_h_364_, lean_object* v_k_365_){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_363_, v_k_365_);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_ctorElim___boxed(lean_object* v_motive_367_, lean_object* v_ctorIdx_368_, lean_object* v_t_369_, lean_object* v_h_370_, lean_object* v_k_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim(v_motive_367_, v_ctorIdx_368_, v_t_369_, v_h_370_, v_k_371_);
lean_dec(v_ctorIdx_368_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_not_elim___redArg(lean_object* v_t_373_, lean_object* v_not_374_){
_start:
{
lean_object* v___x_375_; 
v___x_375_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_373_, v_not_374_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_not_elim(lean_object* v_motive_376_, lean_object* v_t_377_, lean_object* v_h_378_, lean_object* v_not_379_){
_start:
{
lean_object* v___x_380_; 
v___x_380_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_377_, v_not_379_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_rotateLeft_elim___redArg(lean_object* v_t_381_, lean_object* v_rotateLeft_382_){
_start:
{
lean_object* v___x_383_; 
v___x_383_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_381_, v_rotateLeft_382_);
return v___x_383_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_rotateLeft_elim(lean_object* v_motive_384_, lean_object* v_t_385_, lean_object* v_h_386_, lean_object* v_rotateLeft_387_){
_start:
{
lean_object* v___x_388_; 
v___x_388_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_385_, v_rotateLeft_387_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_rotateRight_elim___redArg(lean_object* v_t_389_, lean_object* v_rotateRight_390_){
_start:
{
lean_object* v___x_391_; 
v___x_391_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_389_, v_rotateRight_390_);
return v___x_391_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_rotateRight_elim(lean_object* v_motive_392_, lean_object* v_t_393_, lean_object* v_h_394_, lean_object* v_rotateRight_395_){
_start:
{
lean_object* v___x_396_; 
v___x_396_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_393_, v_rotateRight_395_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_arithShiftRightConst_elim___redArg(lean_object* v_t_397_, lean_object* v_arithShiftRightConst_398_){
_start:
{
lean_object* v___x_399_; 
v___x_399_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_397_, v_arithShiftRightConst_398_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_arithShiftRightConst_elim(lean_object* v_motive_400_, lean_object* v_t_401_, lean_object* v_h_402_, lean_object* v_arithShiftRightConst_403_){
_start:
{
lean_object* v___x_404_; 
v___x_404_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_401_, v_arithShiftRightConst_403_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_reverse_elim___redArg(lean_object* v_t_405_, lean_object* v_reverse_406_){
_start:
{
lean_object* v___x_407_; 
v___x_407_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_405_, v_reverse_406_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_reverse_elim(lean_object* v_motive_408_, lean_object* v_t_409_, lean_object* v_h_410_, lean_object* v_reverse_411_){
_start:
{
lean_object* v___x_412_; 
v___x_412_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_409_, v_reverse_411_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_clz_elim___redArg(lean_object* v_t_413_, lean_object* v_clz_414_){
_start:
{
lean_object* v___x_415_; 
v___x_415_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_413_, v_clz_414_);
return v___x_415_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_clz_elim(lean_object* v_motive_416_, lean_object* v_t_417_, lean_object* v_h_418_, lean_object* v_clz_419_){
_start:
{
lean_object* v___x_420_; 
v___x_420_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_417_, v_clz_419_);
return v___x_420_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_cpop_elim___redArg(lean_object* v_t_421_, lean_object* v_cpop_422_){
_start:
{
lean_object* v___x_423_; 
v___x_423_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_421_, v_cpop_422_);
return v___x_423_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_cpop_elim(lean_object* v_motive_424_, lean_object* v_t_425_, lean_object* v_h_426_, lean_object* v_cpop_427_){
_start:
{
lean_object* v___x_428_; 
v___x_428_ = l_Std_Tactic_BVDecide_BVUnOp_ctorElim___redArg(v_t_425_, v_cpop_427_);
return v___x_428_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVUnOp_hash(lean_object* v_t_429_){
_start:
{
switch(lean_obj_tag(v_t_429_))
{
case 0:
{
uint64_t v___x_430_; 
v___x_430_ = 0ULL;
return v___x_430_;
}
case 1:
{
lean_object* v_n_431_; uint64_t v___x_432_; uint64_t v___x_433_; uint64_t v___x_434_; 
v_n_431_ = lean_ctor_get(v_t_429_, 0);
v___x_432_ = 1ULL;
v___x_433_ = lean_uint64_of_nat(v_n_431_);
v___x_434_ = lean_uint64_mix_hash(v___x_432_, v___x_433_);
return v___x_434_;
}
case 2:
{
lean_object* v_n_435_; uint64_t v___x_436_; uint64_t v___x_437_; uint64_t v___x_438_; 
v_n_435_ = lean_ctor_get(v_t_429_, 0);
v___x_436_ = 2ULL;
v___x_437_ = lean_uint64_of_nat(v_n_435_);
v___x_438_ = lean_uint64_mix_hash(v___x_436_, v___x_437_);
return v___x_438_;
}
case 3:
{
lean_object* v_n_439_; uint64_t v___x_440_; uint64_t v___x_441_; uint64_t v___x_442_; 
v_n_439_ = lean_ctor_get(v_t_429_, 0);
v___x_440_ = 3ULL;
v___x_441_ = lean_uint64_of_nat(v_n_439_);
v___x_442_ = lean_uint64_mix_hash(v___x_440_, v___x_441_);
return v___x_442_;
}
case 4:
{
uint64_t v___x_443_; 
v___x_443_ = 4ULL;
return v___x_443_;
}
case 5:
{
uint64_t v___x_444_; 
v___x_444_ = 5ULL;
return v___x_444_;
}
case 6:
{
uint64_t v___x_445_; 
v___x_445_ = 6ULL;
return v___x_445_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVUnOp_hash___boxed(lean_object* v_t_446_){
_start:
{
uint64_t v_res_447_; lean_object* v_r_448_; 
v_res_447_ = l_Std_Tactic_BVDecide_instHashableBVUnOp_hash(v_t_446_);
lean_dec(v_t_446_);
v_r_448_ = lean_box_uint64(v_res_447_);
return v_r_448_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVUnOp_decEq(lean_object* v_x_451_, lean_object* v_x_452_){
_start:
{
switch(lean_obj_tag(v_x_451_))
{
case 0:
{
if (lean_obj_tag(v_x_452_) == 0)
{
uint8_t v___x_453_; 
v___x_453_ = 1;
return v___x_453_;
}
else
{
uint8_t v___x_454_; 
v___x_454_ = 0;
return v___x_454_;
}
}
case 1:
{
if (lean_obj_tag(v_x_452_) == 1)
{
lean_object* v_n_455_; lean_object* v_n_456_; uint8_t v___x_457_; 
v_n_455_ = lean_ctor_get(v_x_451_, 0);
v_n_456_ = lean_ctor_get(v_x_452_, 0);
v___x_457_ = lean_nat_dec_eq(v_n_455_, v_n_456_);
return v___x_457_;
}
else
{
uint8_t v___x_458_; 
v___x_458_ = 0;
return v___x_458_;
}
}
case 2:
{
if (lean_obj_tag(v_x_452_) == 2)
{
lean_object* v_n_459_; lean_object* v_n_460_; uint8_t v___x_461_; 
v_n_459_ = lean_ctor_get(v_x_451_, 0);
v_n_460_ = lean_ctor_get(v_x_452_, 0);
v___x_461_ = lean_nat_dec_eq(v_n_459_, v_n_460_);
return v___x_461_;
}
else
{
uint8_t v___x_462_; 
v___x_462_ = 0;
return v___x_462_;
}
}
case 3:
{
if (lean_obj_tag(v_x_452_) == 3)
{
lean_object* v_n_463_; lean_object* v_n_464_; uint8_t v___x_465_; 
v_n_463_ = lean_ctor_get(v_x_451_, 0);
v_n_464_ = lean_ctor_get(v_x_452_, 0);
v___x_465_ = lean_nat_dec_eq(v_n_463_, v_n_464_);
return v___x_465_;
}
else
{
uint8_t v___x_466_; 
v___x_466_ = 0;
return v___x_466_;
}
}
case 4:
{
if (lean_obj_tag(v_x_452_) == 4)
{
uint8_t v___x_467_; 
v___x_467_ = 1;
return v___x_467_;
}
else
{
uint8_t v___x_468_; 
v___x_468_ = 0;
return v___x_468_;
}
}
case 5:
{
if (lean_obj_tag(v_x_452_) == 5)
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
case 6:
{
if (lean_obj_tag(v_x_452_) == 6)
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
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVUnOp_decEq___boxed(lean_object* v_x_473_, lean_object* v_x_474_){
_start:
{
uint8_t v_res_475_; lean_object* v_r_476_; 
v_res_475_ = l_Std_Tactic_BVDecide_instDecidableEqBVUnOp_decEq(v_x_473_, v_x_474_);
lean_dec(v_x_474_);
lean_dec(v_x_473_);
v_r_476_ = lean_box(v_res_475_);
return v_r_476_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVUnOp(lean_object* v_x_477_, lean_object* v_x_478_){
_start:
{
uint8_t v___x_479_; 
v___x_479_ = l_Std_Tactic_BVDecide_instDecidableEqBVUnOp_decEq(v_x_477_, v_x_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVUnOp___boxed(lean_object* v_x_480_, lean_object* v_x_481_){
_start:
{
uint8_t v_res_482_; lean_object* v_r_483_; 
v_res_482_ = l_Std_Tactic_BVDecide_instDecidableEqBVUnOp(v_x_480_, v_x_481_);
lean_dec(v_x_481_);
lean_dec(v_x_480_);
v_r_483_ = lean_box(v_res_482_);
return v_r_483_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_toString(lean_object* v_x_491_){
_start:
{
switch(lean_obj_tag(v_x_491_))
{
case 0:
{
lean_object* v___x_492_; 
v___x_492_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVUnOp_toString___closed__0));
return v___x_492_;
}
case 1:
{
lean_object* v_n_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; 
v_n_493_ = lean_ctor_get(v_x_491_, 0);
v___x_494_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVUnOp_toString___closed__1));
v___x_495_ = l_Nat_reprFast(v_n_493_);
v___x_496_ = lean_string_append(v___x_494_, v___x_495_);
lean_dec_ref(v___x_495_);
return v___x_496_;
}
case 2:
{
lean_object* v_n_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; 
v_n_497_ = lean_ctor_get(v_x_491_, 0);
v___x_498_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVUnOp_toString___closed__2));
v___x_499_ = l_Nat_reprFast(v_n_497_);
v___x_500_ = lean_string_append(v___x_498_, v___x_499_);
lean_dec_ref(v___x_499_);
return v___x_500_;
}
case 3:
{
lean_object* v_n_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; 
v_n_501_ = lean_ctor_get(v_x_491_, 0);
v___x_502_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVUnOp_toString___closed__3));
v___x_503_ = l_Nat_reprFast(v_n_501_);
v___x_504_ = lean_string_append(v___x_502_, v___x_503_);
lean_dec_ref(v___x_503_);
return v___x_504_;
}
case 4:
{
lean_object* v___x_505_; 
v___x_505_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVUnOp_toString___closed__4));
return v___x_505_;
}
case 5:
{
lean_object* v___x_506_; 
v___x_506_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVUnOp_toString___closed__5));
return v___x_506_;
}
case 6:
{
lean_object* v___x_507_; 
v___x_507_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVUnOp_toString___closed__6));
return v___x_507_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_toString___boxed(lean_object* v_x_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l_Std_Tactic_BVDecide_BVUnOp_toString(v_x_508_);
lean_dec(v_x_508_);
return v_res_509_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_eval(lean_object* v_w_512_, lean_object* v_x_513_, lean_object* v_a_514_){
_start:
{
switch(lean_obj_tag(v_x_513_))
{
case 0:
{
lean_object* v___x_515_; 
v___x_515_ = l_BitVec_not(v_w_512_, v_a_514_);
lean_dec(v_a_514_);
lean_dec(v_w_512_);
return v___x_515_;
}
case 1:
{
lean_object* v_n_516_; lean_object* v___x_517_; 
v_n_516_ = lean_ctor_get(v_x_513_, 0);
v___x_517_ = l_BitVec_rotateLeft(v_w_512_, v_a_514_, v_n_516_);
lean_dec(v_a_514_);
lean_dec(v_w_512_);
return v___x_517_;
}
case 2:
{
lean_object* v_n_518_; lean_object* v___x_519_; 
v_n_518_ = lean_ctor_get(v_x_513_, 0);
v___x_519_ = l_BitVec_rotateRight(v_w_512_, v_a_514_, v_n_518_);
lean_dec(v_a_514_);
lean_dec(v_w_512_);
return v___x_519_;
}
case 3:
{
lean_object* v_n_520_; lean_object* v___x_521_; 
v_n_520_ = lean_ctor_get(v_x_513_, 0);
v___x_521_ = l_BitVec_sshiftRight(v_w_512_, v_a_514_, v_n_520_);
lean_dec(v_w_512_);
return v___x_521_;
}
case 4:
{
lean_object* v___x_522_; 
v___x_522_ = l_BitVec_reverse(v_w_512_, v_a_514_);
lean_dec(v_a_514_);
lean_dec(v_w_512_);
return v___x_522_;
}
case 5:
{
lean_object* v___x_523_; 
v___x_523_ = l_BitVec_clzFast(v_w_512_, v_a_514_);
lean_dec(v_a_514_);
lean_dec(v_w_512_);
return v___x_523_;
}
case 6:
{
lean_object* v___x_524_; 
v___x_524_ = l_BitVec_cpop(v_w_512_, v_a_514_);
lean_dec(v_a_514_);
return v___x_524_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVUnOp_eval___boxed(lean_object* v_w_525_, lean_object* v_x_526_, lean_object* v_a_527_){
_start:
{
lean_object* v_res_528_; 
v_res_528_ = l_Std_Tactic_BVDecide_BVUnOp_eval(v_w_525_, v_x_526_, v_a_527_);
lean_dec(v_x_526_);
return v_res_528_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl___redArg(lean_object* v_x_529_){
_start:
{
lean_object* v___x_530_; 
v___x_530_ = lean_obj_tag_nat(v_x_529_);
return v___x_530_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl___redArg___boxed(lean_object* v_x_531_){
_start:
{
lean_object* v_res_532_; 
v_res_532_ = l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl___redArg(v_x_531_);
lean_dec_ref(v_x_531_);
return v_res_532_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl(lean_object* v_a_533_, lean_object* v_x_534_){
_start:
{
lean_object* v___x_535_; 
v___x_535_ = lean_obj_tag_nat(v_x_534_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl___boxed(lean_object* v_a_536_, lean_object* v_x_537_){
_start:
{
lean_object* v_res_538_; 
v_res_538_ = l_Std_Tactic_BVDecide_BVExpr_ctorIdx___impl(v_a_536_, v_x_537_);
lean_dec_ref(v_x_537_);
lean_dec(v_a_536_);
return v_res_538_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(lean_object* v_t_539_, lean_object* v_k_540_){
_start:
{
switch(lean_ptr_tag(v_t_539_))
{
case 0:
{
lean_object* v_w_541_; lean_object* v_idx_542_; lean_object* v___x_543_; 
v_w_541_ = lean_ctor_get(v_t_539_, 0);
lean_inc(v_w_541_);
v_idx_542_ = lean_ctor_get(v_t_539_, 1);
lean_inc(v_idx_542_);
lean_dec_ref_known(v_t_539_, 2);
v___x_543_ = lean_apply_2(v_k_540_, v_w_541_, v_idx_542_);
return v___x_543_;
}
case 1:
{
lean_object* v_w_544_; lean_object* v_val_545_; lean_object* v___x_546_; 
v_w_544_ = lean_ctor_get(v_t_539_, 0);
lean_inc(v_w_544_);
v_val_545_ = lean_ctor_get(v_t_539_, 1);
lean_inc(v_val_545_);
lean_dec_ref_known(v_t_539_, 2);
v___x_546_ = lean_apply_2(v_k_540_, v_w_544_, v_val_545_);
return v___x_546_;
}
case 2:
{
lean_object* v_w_547_; lean_object* v_start_548_; lean_object* v_len_549_; lean_object* v_expr_550_; lean_object* v___x_551_; 
v_w_547_ = lean_ctor_get(v_t_539_, 0);
lean_inc(v_w_547_);
v_start_548_ = lean_ctor_get(v_t_539_, 1);
lean_inc(v_start_548_);
v_len_549_ = lean_ctor_get(v_t_539_, 2);
lean_inc(v_len_549_);
v_expr_550_ = lean_ctor_get(v_t_539_, 3);
lean_inc_ref(v_expr_550_);
lean_dec_ref_known(v_t_539_, 4);
v___x_551_ = lean_apply_4(v_k_540_, v_w_547_, v_start_548_, v_len_549_, v_expr_550_);
return v___x_551_;
}
case 3:
{
lean_object* v_w_552_; lean_object* v_lhs_553_; uint8_t v_op_554_; lean_object* v_rhs_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v_w_552_ = lean_ctor_get(v_t_539_, 0);
lean_inc(v_w_552_);
v_lhs_553_ = lean_ctor_get(v_t_539_, 1);
lean_inc_ref(v_lhs_553_);
v_op_554_ = lean_ctor_get_uint8(v_t_539_, sizeof(void*)*3);
v_rhs_555_ = lean_ctor_get(v_t_539_, 2);
lean_inc_ref(v_rhs_555_);
lean_dec_ref_known(v_t_539_, 3);
v___x_556_ = lean_box(v_op_554_);
v___x_557_ = lean_apply_4(v_k_540_, v_w_552_, v_lhs_553_, v___x_556_, v_rhs_555_);
return v___x_557_;
}
case 4:
{
lean_object* v_w_558_; lean_object* v_op_559_; lean_object* v_operand_560_; lean_object* v___x_561_; 
v_w_558_ = lean_ctor_get(v_t_539_, 0);
lean_inc(v_w_558_);
v_op_559_ = lean_ctor_get(v_t_539_, 1);
lean_inc(v_op_559_);
v_operand_560_ = lean_ctor_get(v_t_539_, 2);
lean_inc_ref(v_operand_560_);
lean_dec_ref_known(v_t_539_, 3);
v___x_561_ = lean_apply_3(v_k_540_, v_w_558_, v_op_559_, v_operand_560_);
return v___x_561_;
}
case 5:
{
lean_object* v_l_562_; lean_object* v_r_563_; lean_object* v_w_564_; lean_object* v_lhs_565_; lean_object* v_rhs_566_; lean_object* v___x_567_; 
v_l_562_ = lean_ctor_get(v_t_539_, 0);
lean_inc(v_l_562_);
v_r_563_ = lean_ctor_get(v_t_539_, 1);
lean_inc(v_r_563_);
v_w_564_ = lean_ctor_get(v_t_539_, 2);
lean_inc(v_w_564_);
v_lhs_565_ = lean_ctor_get(v_t_539_, 3);
lean_inc_ref(v_lhs_565_);
v_rhs_566_ = lean_ctor_get(v_t_539_, 4);
lean_inc_ref(v_rhs_566_);
lean_dec_ref_known(v_t_539_, 5);
v___x_567_ = lean_apply_6(v_k_540_, v_l_562_, v_r_563_, v_w_564_, v_lhs_565_, v_rhs_566_, lean_box(0));
return v___x_567_;
}
case 6:
{
lean_object* v_w_568_; lean_object* v_w_x27_569_; lean_object* v_n_570_; lean_object* v_expr_571_; lean_object* v___x_572_; 
v_w_568_ = lean_ctor_get(v_t_539_, 0);
lean_inc(v_w_568_);
v_w_x27_569_ = lean_ctor_get(v_t_539_, 1);
lean_inc(v_w_x27_569_);
v_n_570_ = lean_ctor_get(v_t_539_, 2);
lean_inc(v_n_570_);
v_expr_571_ = lean_ctor_get(v_t_539_, 3);
lean_inc_ref(v_expr_571_);
lean_dec_ref_known(v_t_539_, 4);
v___x_572_ = lean_apply_5(v_k_540_, v_w_568_, v_w_x27_569_, v_n_570_, v_expr_571_, lean_box(0));
return v___x_572_;
}
default: 
{
lean_object* v_m_573_; lean_object* v_n_574_; lean_object* v_lhs_575_; lean_object* v_rhs_576_; lean_object* v___x_577_; 
v_m_573_ = lean_ctor_get(v_t_539_, 0);
lean_inc(v_m_573_);
v_n_574_ = lean_ctor_get(v_t_539_, 1);
lean_inc(v_n_574_);
v_lhs_575_ = lean_ctor_get(v_t_539_, 2);
lean_inc_ref(v_lhs_575_);
v_rhs_576_ = lean_ctor_get(v_t_539_, 3);
lean_inc_ref(v_rhs_576_);
lean_dec_ref(v_t_539_);
v___x_577_ = lean_apply_4(v_k_540_, v_m_573_, v_n_574_, v_lhs_575_, v_rhs_576_);
return v___x_577_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorElim(lean_object* v_motive_578_, lean_object* v_ctorIdx_579_, lean_object* v_a_580_, lean_object* v_t_581_, lean_object* v_h_582_, lean_object* v_k_583_){
_start:
{
lean_object* v___x_584_; 
v___x_584_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_581_, v_k_583_);
return v___x_584_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_ctorElim___boxed(lean_object* v_motive_585_, lean_object* v_ctorIdx_586_, lean_object* v_a_587_, lean_object* v_t_588_, lean_object* v_h_589_, lean_object* v_k_590_){
_start:
{
lean_object* v_res_591_; 
v_res_591_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim(v_motive_585_, v_ctorIdx_586_, v_a_587_, v_t_588_, v_h_589_, v_k_590_);
lean_dec(v_a_587_);
lean_dec(v_ctorIdx_586_);
return v_res_591_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_var_elim___redArg(lean_object* v_t_592_, lean_object* v_var_593_){
_start:
{
lean_object* v___x_594_; 
v___x_594_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_592_, v_var_593_);
return v___x_594_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_var_elim(lean_object* v_motive_595_, lean_object* v_a_596_, lean_object* v_t_597_, lean_object* v_h_598_, lean_object* v_var_599_){
_start:
{
lean_object* v___x_600_; 
v___x_600_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_597_, v_var_599_);
return v___x_600_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_var_elim___boxed(lean_object* v_motive_601_, lean_object* v_a_602_, lean_object* v_t_603_, lean_object* v_h_604_, lean_object* v_var_605_){
_start:
{
lean_object* v_res_606_; 
v_res_606_ = l_Std_Tactic_BVDecide_BVExpr_var_elim(v_motive_601_, v_a_602_, v_t_603_, v_h_604_, v_var_605_);
lean_dec(v_a_602_);
return v_res_606_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_const_elim___redArg(lean_object* v_t_607_, lean_object* v_const_608_){
_start:
{
lean_object* v___x_609_; 
v___x_609_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_607_, v_const_608_);
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_const_elim(lean_object* v_motive_610_, lean_object* v_a_611_, lean_object* v_t_612_, lean_object* v_h_613_, lean_object* v_const_614_){
_start:
{
lean_object* v___x_615_; 
v___x_615_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_612_, v_const_614_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_const_elim___boxed(lean_object* v_motive_616_, lean_object* v_a_617_, lean_object* v_t_618_, lean_object* v_h_619_, lean_object* v_const_620_){
_start:
{
lean_object* v_res_621_; 
v_res_621_ = l_Std_Tactic_BVDecide_BVExpr_const_elim(v_motive_616_, v_a_617_, v_t_618_, v_h_619_, v_const_620_);
lean_dec(v_a_617_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_extract_elim___redArg(lean_object* v_t_622_, lean_object* v_extract_623_){
_start:
{
lean_object* v___x_624_; 
v___x_624_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_622_, v_extract_623_);
return v___x_624_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_extract_elim(lean_object* v_motive_625_, lean_object* v_a_626_, lean_object* v_t_627_, lean_object* v_h_628_, lean_object* v_extract_629_){
_start:
{
lean_object* v___x_630_; 
v___x_630_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_627_, v_extract_629_);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_extract_elim___boxed(lean_object* v_motive_631_, lean_object* v_a_632_, lean_object* v_t_633_, lean_object* v_h_634_, lean_object* v_extract_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l_Std_Tactic_BVDecide_BVExpr_extract_elim(v_motive_631_, v_a_632_, v_t_633_, v_h_634_, v_extract_635_);
lean_dec(v_a_632_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin_elim___redArg(lean_object* v_t_637_, lean_object* v_bin_638_){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_637_, v_bin_638_);
return v___x_639_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin_elim(lean_object* v_motive_640_, lean_object* v_a_641_, lean_object* v_t_642_, lean_object* v_h_643_, lean_object* v_bin_644_){
_start:
{
lean_object* v___x_645_; 
v___x_645_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_642_, v_bin_644_);
return v___x_645_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin_elim___boxed(lean_object* v_motive_646_, lean_object* v_a_647_, lean_object* v_t_648_, lean_object* v_h_649_, lean_object* v_bin_650_){
_start:
{
lean_object* v_res_651_; 
v_res_651_ = l_Std_Tactic_BVDecide_BVExpr_bin_elim(v_motive_646_, v_a_647_, v_t_648_, v_h_649_, v_bin_650_);
lean_dec(v_a_647_);
return v_res_651_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_un_elim___redArg(lean_object* v_t_652_, lean_object* v_un_653_){
_start:
{
lean_object* v___x_654_; 
v___x_654_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_652_, v_un_653_);
return v___x_654_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_un_elim(lean_object* v_motive_655_, lean_object* v_a_656_, lean_object* v_t_657_, lean_object* v_h_658_, lean_object* v_un_659_){
_start:
{
lean_object* v___x_660_; 
v___x_660_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_657_, v_un_659_);
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_un_elim___boxed(lean_object* v_motive_661_, lean_object* v_a_662_, lean_object* v_t_663_, lean_object* v_h_664_, lean_object* v_un_665_){
_start:
{
lean_object* v_res_666_; 
v_res_666_ = l_Std_Tactic_BVDecide_BVExpr_un_elim(v_motive_661_, v_a_662_, v_t_663_, v_h_664_, v_un_665_);
lean_dec(v_a_662_);
return v_res_666_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append_elim___redArg(lean_object* v_t_667_, lean_object* v_append_668_){
_start:
{
lean_object* v___x_669_; 
v___x_669_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_667_, v_append_668_);
return v___x_669_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append_elim(lean_object* v_motive_670_, lean_object* v_a_671_, lean_object* v_t_672_, lean_object* v_h_673_, lean_object* v_append_674_){
_start:
{
lean_object* v___x_675_; 
v___x_675_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_672_, v_append_674_);
return v___x_675_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append_elim___boxed(lean_object* v_motive_676_, lean_object* v_a_677_, lean_object* v_t_678_, lean_object* v_h_679_, lean_object* v_append_680_){
_start:
{
lean_object* v_res_681_; 
v_res_681_ = l_Std_Tactic_BVDecide_BVExpr_append_elim(v_motive_676_, v_a_677_, v_t_678_, v_h_679_, v_append_680_);
lean_dec(v_a_677_);
return v_res_681_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate_elim___redArg(lean_object* v_t_682_, lean_object* v_replicate_683_){
_start:
{
lean_object* v___x_684_; 
v___x_684_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_682_, v_replicate_683_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate_elim(lean_object* v_motive_685_, lean_object* v_a_686_, lean_object* v_t_687_, lean_object* v_h_688_, lean_object* v_replicate_689_){
_start:
{
lean_object* v___x_690_; 
v___x_690_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_687_, v_replicate_689_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate_elim___boxed(lean_object* v_motive_691_, lean_object* v_a_692_, lean_object* v_t_693_, lean_object* v_h_694_, lean_object* v_replicate_695_){
_start:
{
lean_object* v_res_696_; 
v_res_696_ = l_Std_Tactic_BVDecide_BVExpr_replicate_elim(v_motive_691_, v_a_692_, v_t_693_, v_h_694_, v_replicate_695_);
lean_dec(v_a_692_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftLeft_elim___redArg(lean_object* v_t_697_, lean_object* v_shiftLeft_698_){
_start:
{
lean_object* v___x_699_; 
v___x_699_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_697_, v_shiftLeft_698_);
return v___x_699_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftLeft_elim(lean_object* v_motive_700_, lean_object* v_a_701_, lean_object* v_t_702_, lean_object* v_h_703_, lean_object* v_shiftLeft_704_){
_start:
{
lean_object* v___x_705_; 
v___x_705_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_702_, v_shiftLeft_704_);
return v___x_705_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftLeft_elim___boxed(lean_object* v_motive_706_, lean_object* v_a_707_, lean_object* v_t_708_, lean_object* v_h_709_, lean_object* v_shiftLeft_710_){
_start:
{
lean_object* v_res_711_; 
v_res_711_ = l_Std_Tactic_BVDecide_BVExpr_shiftLeft_elim(v_motive_706_, v_a_707_, v_t_708_, v_h_709_, v_shiftLeft_710_);
lean_dec(v_a_707_);
return v_res_711_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftRight_elim___redArg(lean_object* v_t_712_, lean_object* v_shiftRight_713_){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_712_, v_shiftRight_713_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftRight_elim(lean_object* v_motive_715_, lean_object* v_a_716_, lean_object* v_t_717_, lean_object* v_h_718_, lean_object* v_shiftRight_719_){
_start:
{
lean_object* v___x_720_; 
v___x_720_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_717_, v_shiftRight_719_);
return v___x_720_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftRight_elim___boxed(lean_object* v_motive_721_, lean_object* v_a_722_, lean_object* v_t_723_, lean_object* v_h_724_, lean_object* v_shiftRight_725_){
_start:
{
lean_object* v_res_726_; 
v_res_726_ = l_Std_Tactic_BVDecide_BVExpr_shiftRight_elim(v_motive_721_, v_a_722_, v_t_723_, v_h_724_, v_shiftRight_725_);
lean_dec(v_a_722_);
return v_res_726_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_arithShiftRight_elim___redArg(lean_object* v_t_727_, lean_object* v_arithShiftRight_728_){
_start:
{
lean_object* v___x_729_; 
v___x_729_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_727_, v_arithShiftRight_728_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_arithShiftRight_elim(lean_object* v_motive_730_, lean_object* v_a_731_, lean_object* v_t_732_, lean_object* v_h_733_, lean_object* v_arithShiftRight_734_){
_start:
{
lean_object* v___x_735_; 
v___x_735_ = l_Std_Tactic_BVDecide_BVExpr_ctorElim___redArg(v_t_732_, v_arithShiftRight_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_arithShiftRight_elim___boxed(lean_object* v_motive_736_, lean_object* v_a_737_, lean_object* v_t_738_, lean_object* v_h_739_, lean_object* v_arithShiftRight_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l_Std_Tactic_BVDecide_BVExpr_arithShiftRight_elim(v_motive_736_, v_a_737_, v_t_738_, v_h_739_, v_arithShiftRight_740_);
lean_dec(v_a_737_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_casesOn___override___redArg(lean_object* v_t_742_, lean_object* v_var_743_, lean_object* v_const_744_, lean_object* v_extract_745_, lean_object* v_bin_746_, lean_object* v_un_747_, lean_object* v_append_748_, lean_object* v_replicate_749_, lean_object* v_shiftLeft_750_, lean_object* v_shiftRight_751_, lean_object* v_arithShiftRight_752_){
_start:
{
switch(lean_ptr_tag(v_t_742_))
{
case 0:
{
lean_object* v_w_753_; lean_object* v_idx_754_; lean_object* v___x_755_; 
lean_dec(v_arithShiftRight_752_);
lean_dec(v_shiftRight_751_);
lean_dec(v_shiftLeft_750_);
lean_dec(v_replicate_749_);
lean_dec(v_append_748_);
lean_dec(v_un_747_);
lean_dec(v_bin_746_);
lean_dec(v_extract_745_);
lean_dec(v_const_744_);
v_w_753_ = lean_ctor_get(v_t_742_, 0);
lean_inc(v_w_753_);
v_idx_754_ = lean_ctor_get(v_t_742_, 1);
lean_inc(v_idx_754_);
lean_dec_ref_known(v_t_742_, 2);
v___x_755_ = lean_apply_2(v_var_743_, v_w_753_, v_idx_754_);
return v___x_755_;
}
case 1:
{
lean_object* v_w_756_; lean_object* v_val_757_; lean_object* v___x_758_; 
lean_dec(v_arithShiftRight_752_);
lean_dec(v_shiftRight_751_);
lean_dec(v_shiftLeft_750_);
lean_dec(v_replicate_749_);
lean_dec(v_append_748_);
lean_dec(v_un_747_);
lean_dec(v_bin_746_);
lean_dec(v_extract_745_);
lean_dec(v_var_743_);
v_w_756_ = lean_ctor_get(v_t_742_, 0);
lean_inc(v_w_756_);
v_val_757_ = lean_ctor_get(v_t_742_, 1);
lean_inc(v_val_757_);
lean_dec_ref_known(v_t_742_, 2);
v___x_758_ = lean_apply_2(v_const_744_, v_w_756_, v_val_757_);
return v___x_758_;
}
case 2:
{
lean_object* v_w_759_; lean_object* v_start_760_; lean_object* v_len_761_; lean_object* v_expr_762_; lean_object* v___x_763_; 
lean_dec(v_arithShiftRight_752_);
lean_dec(v_shiftRight_751_);
lean_dec(v_shiftLeft_750_);
lean_dec(v_replicate_749_);
lean_dec(v_append_748_);
lean_dec(v_un_747_);
lean_dec(v_bin_746_);
lean_dec(v_const_744_);
lean_dec(v_var_743_);
v_w_759_ = lean_ctor_get(v_t_742_, 0);
lean_inc(v_w_759_);
v_start_760_ = lean_ctor_get(v_t_742_, 1);
lean_inc(v_start_760_);
v_len_761_ = lean_ctor_get(v_t_742_, 2);
lean_inc(v_len_761_);
v_expr_762_ = lean_ctor_get(v_t_742_, 3);
lean_inc_ref(v_expr_762_);
lean_dec_ref_known(v_t_742_, 4);
v___x_763_ = lean_apply_4(v_extract_745_, v_w_759_, v_start_760_, v_len_761_, v_expr_762_);
return v___x_763_;
}
case 3:
{
lean_object* v_w_764_; lean_object* v_lhs_765_; uint8_t v_op_766_; lean_object* v_rhs_767_; lean_object* v___x_768_; lean_object* v___x_769_; 
lean_dec(v_arithShiftRight_752_);
lean_dec(v_shiftRight_751_);
lean_dec(v_shiftLeft_750_);
lean_dec(v_replicate_749_);
lean_dec(v_append_748_);
lean_dec(v_un_747_);
lean_dec(v_extract_745_);
lean_dec(v_const_744_);
lean_dec(v_var_743_);
v_w_764_ = lean_ctor_get(v_t_742_, 0);
lean_inc(v_w_764_);
v_lhs_765_ = lean_ctor_get(v_t_742_, 1);
lean_inc_ref(v_lhs_765_);
v_op_766_ = lean_ctor_get_uint8(v_t_742_, sizeof(void*)*3 + 8);
v_rhs_767_ = lean_ctor_get(v_t_742_, 2);
lean_inc_ref(v_rhs_767_);
lean_dec_ref_known(v_t_742_, 3);
v___x_768_ = lean_box(v_op_766_);
v___x_769_ = lean_apply_4(v_bin_746_, v_w_764_, v_lhs_765_, v___x_768_, v_rhs_767_);
return v___x_769_;
}
case 4:
{
lean_object* v_w_770_; lean_object* v_op_771_; lean_object* v_operand_772_; lean_object* v___x_773_; 
lean_dec(v_arithShiftRight_752_);
lean_dec(v_shiftRight_751_);
lean_dec(v_shiftLeft_750_);
lean_dec(v_replicate_749_);
lean_dec(v_append_748_);
lean_dec(v_bin_746_);
lean_dec(v_extract_745_);
lean_dec(v_const_744_);
lean_dec(v_var_743_);
v_w_770_ = lean_ctor_get(v_t_742_, 0);
lean_inc(v_w_770_);
v_op_771_ = lean_ctor_get(v_t_742_, 1);
lean_inc(v_op_771_);
v_operand_772_ = lean_ctor_get(v_t_742_, 2);
lean_inc_ref(v_operand_772_);
lean_dec_ref_known(v_t_742_, 3);
v___x_773_ = lean_apply_3(v_un_747_, v_w_770_, v_op_771_, v_operand_772_);
return v___x_773_;
}
case 5:
{
lean_object* v_l_774_; lean_object* v_r_775_; lean_object* v_w_776_; lean_object* v_lhs_777_; lean_object* v_rhs_778_; lean_object* v___x_779_; 
lean_dec(v_arithShiftRight_752_);
lean_dec(v_shiftRight_751_);
lean_dec(v_shiftLeft_750_);
lean_dec(v_replicate_749_);
lean_dec(v_un_747_);
lean_dec(v_bin_746_);
lean_dec(v_extract_745_);
lean_dec(v_const_744_);
lean_dec(v_var_743_);
v_l_774_ = lean_ctor_get(v_t_742_, 0);
lean_inc(v_l_774_);
v_r_775_ = lean_ctor_get(v_t_742_, 1);
lean_inc(v_r_775_);
v_w_776_ = lean_ctor_get(v_t_742_, 2);
lean_inc(v_w_776_);
v_lhs_777_ = lean_ctor_get(v_t_742_, 3);
lean_inc_ref(v_lhs_777_);
v_rhs_778_ = lean_ctor_get(v_t_742_, 4);
lean_inc_ref(v_rhs_778_);
lean_dec_ref_known(v_t_742_, 5);
v___x_779_ = lean_apply_6(v_append_748_, v_l_774_, v_r_775_, v_w_776_, v_lhs_777_, v_rhs_778_, lean_box(0));
return v___x_779_;
}
case 6:
{
lean_object* v_w_780_; lean_object* v_w_x27_781_; lean_object* v_n_782_; lean_object* v_expr_783_; lean_object* v___x_784_; 
lean_dec(v_arithShiftRight_752_);
lean_dec(v_shiftRight_751_);
lean_dec(v_shiftLeft_750_);
lean_dec(v_append_748_);
lean_dec(v_un_747_);
lean_dec(v_bin_746_);
lean_dec(v_extract_745_);
lean_dec(v_const_744_);
lean_dec(v_var_743_);
v_w_780_ = lean_ctor_get(v_t_742_, 0);
lean_inc(v_w_780_);
v_w_x27_781_ = lean_ctor_get(v_t_742_, 1);
lean_inc(v_w_x27_781_);
v_n_782_ = lean_ctor_get(v_t_742_, 2);
lean_inc(v_n_782_);
v_expr_783_ = lean_ctor_get(v_t_742_, 3);
lean_inc_ref(v_expr_783_);
lean_dec_ref_known(v_t_742_, 4);
v___x_784_ = lean_apply_5(v_replicate_749_, v_w_780_, v_w_x27_781_, v_n_782_, v_expr_783_, lean_box(0));
return v___x_784_;
}
case 7:
{
lean_object* v_m_785_; lean_object* v_n_786_; lean_object* v_lhs_787_; lean_object* v_rhs_788_; lean_object* v___x_789_; 
lean_dec(v_arithShiftRight_752_);
lean_dec(v_shiftRight_751_);
lean_dec(v_replicate_749_);
lean_dec(v_append_748_);
lean_dec(v_un_747_);
lean_dec(v_bin_746_);
lean_dec(v_extract_745_);
lean_dec(v_const_744_);
lean_dec(v_var_743_);
v_m_785_ = lean_ctor_get(v_t_742_, 0);
lean_inc(v_m_785_);
v_n_786_ = lean_ctor_get(v_t_742_, 1);
lean_inc(v_n_786_);
v_lhs_787_ = lean_ctor_get(v_t_742_, 2);
lean_inc_ref(v_lhs_787_);
v_rhs_788_ = lean_ctor_get(v_t_742_, 3);
lean_inc_ref(v_rhs_788_);
lean_dec_ref_known(v_t_742_, 4);
v___x_789_ = lean_apply_4(v_shiftLeft_750_, v_m_785_, v_n_786_, v_lhs_787_, v_rhs_788_);
return v___x_789_;
}
case 8:
{
lean_object* v_m_790_; lean_object* v_n_791_; lean_object* v_lhs_792_; lean_object* v_rhs_793_; lean_object* v___x_794_; 
lean_dec(v_arithShiftRight_752_);
lean_dec(v_shiftLeft_750_);
lean_dec(v_replicate_749_);
lean_dec(v_append_748_);
lean_dec(v_un_747_);
lean_dec(v_bin_746_);
lean_dec(v_extract_745_);
lean_dec(v_const_744_);
lean_dec(v_var_743_);
v_m_790_ = lean_ctor_get(v_t_742_, 0);
lean_inc(v_m_790_);
v_n_791_ = lean_ctor_get(v_t_742_, 1);
lean_inc(v_n_791_);
v_lhs_792_ = lean_ctor_get(v_t_742_, 2);
lean_inc_ref(v_lhs_792_);
v_rhs_793_ = lean_ctor_get(v_t_742_, 3);
lean_inc_ref(v_rhs_793_);
lean_dec_ref_known(v_t_742_, 4);
v___x_794_ = lean_apply_4(v_shiftRight_751_, v_m_790_, v_n_791_, v_lhs_792_, v_rhs_793_);
return v___x_794_;
}
case 9:
{
lean_object* v_m_795_; lean_object* v_n_796_; lean_object* v_lhs_797_; lean_object* v_rhs_798_; lean_object* v___x_799_; 
lean_dec(v_shiftRight_751_);
lean_dec(v_shiftLeft_750_);
lean_dec(v_replicate_749_);
lean_dec(v_append_748_);
lean_dec(v_un_747_);
lean_dec(v_bin_746_);
lean_dec(v_extract_745_);
lean_dec(v_const_744_);
lean_dec(v_var_743_);
v_m_795_ = lean_ctor_get(v_t_742_, 0);
lean_inc(v_m_795_);
v_n_796_ = lean_ctor_get(v_t_742_, 1);
lean_inc(v_n_796_);
v_lhs_797_ = lean_ctor_get(v_t_742_, 2);
lean_inc_ref(v_lhs_797_);
v_rhs_798_ = lean_ctor_get(v_t_742_, 3);
lean_inc_ref(v_rhs_798_);
lean_dec_ref_known(v_t_742_, 4);
v___x_799_ = lean_apply_4(v_arithShiftRight_752_, v_m_795_, v_n_796_, v_lhs_797_, v_rhs_798_);
return v___x_799_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_casesOn___override(lean_object* v_motive_800_, lean_object* v_a_801_, lean_object* v_t_802_, lean_object* v_var_803_, lean_object* v_const_804_, lean_object* v_extract_805_, lean_object* v_bin_806_, lean_object* v_un_807_, lean_object* v_append_808_, lean_object* v_replicate_809_, lean_object* v_shiftLeft_810_, lean_object* v_shiftRight_811_, lean_object* v_arithShiftRight_812_){
_start:
{
switch(lean_ptr_tag(v_t_802_))
{
case 0:
{
lean_object* v_w_813_; lean_object* v_idx_814_; lean_object* v___x_815_; 
lean_dec(v_arithShiftRight_812_);
lean_dec(v_shiftRight_811_);
lean_dec(v_shiftLeft_810_);
lean_dec(v_replicate_809_);
lean_dec(v_append_808_);
lean_dec(v_un_807_);
lean_dec(v_bin_806_);
lean_dec(v_extract_805_);
lean_dec(v_const_804_);
v_w_813_ = lean_ctor_get(v_t_802_, 0);
lean_inc(v_w_813_);
v_idx_814_ = lean_ctor_get(v_t_802_, 1);
lean_inc(v_idx_814_);
lean_dec_ref_known(v_t_802_, 2);
v___x_815_ = lean_apply_2(v_var_803_, v_w_813_, v_idx_814_);
return v___x_815_;
}
case 1:
{
lean_object* v_w_816_; lean_object* v_val_817_; lean_object* v___x_818_; 
lean_dec(v_arithShiftRight_812_);
lean_dec(v_shiftRight_811_);
lean_dec(v_shiftLeft_810_);
lean_dec(v_replicate_809_);
lean_dec(v_append_808_);
lean_dec(v_un_807_);
lean_dec(v_bin_806_);
lean_dec(v_extract_805_);
lean_dec(v_var_803_);
v_w_816_ = lean_ctor_get(v_t_802_, 0);
lean_inc(v_w_816_);
v_val_817_ = lean_ctor_get(v_t_802_, 1);
lean_inc(v_val_817_);
lean_dec_ref_known(v_t_802_, 2);
v___x_818_ = lean_apply_2(v_const_804_, v_w_816_, v_val_817_);
return v___x_818_;
}
case 2:
{
lean_object* v_w_819_; lean_object* v_start_820_; lean_object* v_len_821_; lean_object* v_expr_822_; lean_object* v___x_823_; 
lean_dec(v_arithShiftRight_812_);
lean_dec(v_shiftRight_811_);
lean_dec(v_shiftLeft_810_);
lean_dec(v_replicate_809_);
lean_dec(v_append_808_);
lean_dec(v_un_807_);
lean_dec(v_bin_806_);
lean_dec(v_const_804_);
lean_dec(v_var_803_);
v_w_819_ = lean_ctor_get(v_t_802_, 0);
lean_inc(v_w_819_);
v_start_820_ = lean_ctor_get(v_t_802_, 1);
lean_inc(v_start_820_);
v_len_821_ = lean_ctor_get(v_t_802_, 2);
lean_inc(v_len_821_);
v_expr_822_ = lean_ctor_get(v_t_802_, 3);
lean_inc_ref(v_expr_822_);
lean_dec_ref_known(v_t_802_, 4);
v___x_823_ = lean_apply_4(v_extract_805_, v_w_819_, v_start_820_, v_len_821_, v_expr_822_);
return v___x_823_;
}
case 3:
{
lean_object* v_w_824_; lean_object* v_lhs_825_; uint8_t v_op_826_; lean_object* v_rhs_827_; lean_object* v___x_828_; lean_object* v___x_829_; 
lean_dec(v_arithShiftRight_812_);
lean_dec(v_shiftRight_811_);
lean_dec(v_shiftLeft_810_);
lean_dec(v_replicate_809_);
lean_dec(v_append_808_);
lean_dec(v_un_807_);
lean_dec(v_extract_805_);
lean_dec(v_const_804_);
lean_dec(v_var_803_);
v_w_824_ = lean_ctor_get(v_t_802_, 0);
lean_inc(v_w_824_);
v_lhs_825_ = lean_ctor_get(v_t_802_, 1);
lean_inc_ref(v_lhs_825_);
v_op_826_ = lean_ctor_get_uint8(v_t_802_, sizeof(void*)*3 + 8);
v_rhs_827_ = lean_ctor_get(v_t_802_, 2);
lean_inc_ref(v_rhs_827_);
lean_dec_ref_known(v_t_802_, 3);
v___x_828_ = lean_box(v_op_826_);
v___x_829_ = lean_apply_4(v_bin_806_, v_w_824_, v_lhs_825_, v___x_828_, v_rhs_827_);
return v___x_829_;
}
case 4:
{
lean_object* v_w_830_; lean_object* v_op_831_; lean_object* v_operand_832_; lean_object* v___x_833_; 
lean_dec(v_arithShiftRight_812_);
lean_dec(v_shiftRight_811_);
lean_dec(v_shiftLeft_810_);
lean_dec(v_replicate_809_);
lean_dec(v_append_808_);
lean_dec(v_bin_806_);
lean_dec(v_extract_805_);
lean_dec(v_const_804_);
lean_dec(v_var_803_);
v_w_830_ = lean_ctor_get(v_t_802_, 0);
lean_inc(v_w_830_);
v_op_831_ = lean_ctor_get(v_t_802_, 1);
lean_inc(v_op_831_);
v_operand_832_ = lean_ctor_get(v_t_802_, 2);
lean_inc_ref(v_operand_832_);
lean_dec_ref_known(v_t_802_, 3);
v___x_833_ = lean_apply_3(v_un_807_, v_w_830_, v_op_831_, v_operand_832_);
return v___x_833_;
}
case 5:
{
lean_object* v_l_834_; lean_object* v_r_835_; lean_object* v_w_836_; lean_object* v_lhs_837_; lean_object* v_rhs_838_; lean_object* v___x_839_; 
lean_dec(v_arithShiftRight_812_);
lean_dec(v_shiftRight_811_);
lean_dec(v_shiftLeft_810_);
lean_dec(v_replicate_809_);
lean_dec(v_un_807_);
lean_dec(v_bin_806_);
lean_dec(v_extract_805_);
lean_dec(v_const_804_);
lean_dec(v_var_803_);
v_l_834_ = lean_ctor_get(v_t_802_, 0);
lean_inc(v_l_834_);
v_r_835_ = lean_ctor_get(v_t_802_, 1);
lean_inc(v_r_835_);
v_w_836_ = lean_ctor_get(v_t_802_, 2);
lean_inc(v_w_836_);
v_lhs_837_ = lean_ctor_get(v_t_802_, 3);
lean_inc_ref(v_lhs_837_);
v_rhs_838_ = lean_ctor_get(v_t_802_, 4);
lean_inc_ref(v_rhs_838_);
lean_dec_ref_known(v_t_802_, 5);
v___x_839_ = lean_apply_6(v_append_808_, v_l_834_, v_r_835_, v_w_836_, v_lhs_837_, v_rhs_838_, lean_box(0));
return v___x_839_;
}
case 6:
{
lean_object* v_w_840_; lean_object* v_w_x27_841_; lean_object* v_n_842_; lean_object* v_expr_843_; lean_object* v___x_844_; 
lean_dec(v_arithShiftRight_812_);
lean_dec(v_shiftRight_811_);
lean_dec(v_shiftLeft_810_);
lean_dec(v_append_808_);
lean_dec(v_un_807_);
lean_dec(v_bin_806_);
lean_dec(v_extract_805_);
lean_dec(v_const_804_);
lean_dec(v_var_803_);
v_w_840_ = lean_ctor_get(v_t_802_, 0);
lean_inc(v_w_840_);
v_w_x27_841_ = lean_ctor_get(v_t_802_, 1);
lean_inc(v_w_x27_841_);
v_n_842_ = lean_ctor_get(v_t_802_, 2);
lean_inc(v_n_842_);
v_expr_843_ = lean_ctor_get(v_t_802_, 3);
lean_inc_ref(v_expr_843_);
lean_dec_ref_known(v_t_802_, 4);
v___x_844_ = lean_apply_5(v_replicate_809_, v_w_840_, v_w_x27_841_, v_n_842_, v_expr_843_, lean_box(0));
return v___x_844_;
}
case 7:
{
lean_object* v_m_845_; lean_object* v_n_846_; lean_object* v_lhs_847_; lean_object* v_rhs_848_; lean_object* v___x_849_; 
lean_dec(v_arithShiftRight_812_);
lean_dec(v_shiftRight_811_);
lean_dec(v_replicate_809_);
lean_dec(v_append_808_);
lean_dec(v_un_807_);
lean_dec(v_bin_806_);
lean_dec(v_extract_805_);
lean_dec(v_const_804_);
lean_dec(v_var_803_);
v_m_845_ = lean_ctor_get(v_t_802_, 0);
lean_inc(v_m_845_);
v_n_846_ = lean_ctor_get(v_t_802_, 1);
lean_inc(v_n_846_);
v_lhs_847_ = lean_ctor_get(v_t_802_, 2);
lean_inc_ref(v_lhs_847_);
v_rhs_848_ = lean_ctor_get(v_t_802_, 3);
lean_inc_ref(v_rhs_848_);
lean_dec_ref_known(v_t_802_, 4);
v___x_849_ = lean_apply_4(v_shiftLeft_810_, v_m_845_, v_n_846_, v_lhs_847_, v_rhs_848_);
return v___x_849_;
}
case 8:
{
lean_object* v_m_850_; lean_object* v_n_851_; lean_object* v_lhs_852_; lean_object* v_rhs_853_; lean_object* v___x_854_; 
lean_dec(v_arithShiftRight_812_);
lean_dec(v_shiftLeft_810_);
lean_dec(v_replicate_809_);
lean_dec(v_append_808_);
lean_dec(v_un_807_);
lean_dec(v_bin_806_);
lean_dec(v_extract_805_);
lean_dec(v_const_804_);
lean_dec(v_var_803_);
v_m_850_ = lean_ctor_get(v_t_802_, 0);
lean_inc(v_m_850_);
v_n_851_ = lean_ctor_get(v_t_802_, 1);
lean_inc(v_n_851_);
v_lhs_852_ = lean_ctor_get(v_t_802_, 2);
lean_inc_ref(v_lhs_852_);
v_rhs_853_ = lean_ctor_get(v_t_802_, 3);
lean_inc_ref(v_rhs_853_);
lean_dec_ref_known(v_t_802_, 4);
v___x_854_ = lean_apply_4(v_shiftRight_811_, v_m_850_, v_n_851_, v_lhs_852_, v_rhs_853_);
return v___x_854_;
}
case 9:
{
lean_object* v_m_855_; lean_object* v_n_856_; lean_object* v_lhs_857_; lean_object* v_rhs_858_; lean_object* v___x_859_; 
lean_dec(v_shiftRight_811_);
lean_dec(v_shiftLeft_810_);
lean_dec(v_replicate_809_);
lean_dec(v_append_808_);
lean_dec(v_un_807_);
lean_dec(v_bin_806_);
lean_dec(v_extract_805_);
lean_dec(v_const_804_);
lean_dec(v_var_803_);
v_m_855_ = lean_ctor_get(v_t_802_, 0);
lean_inc(v_m_855_);
v_n_856_ = lean_ctor_get(v_t_802_, 1);
lean_inc(v_n_856_);
v_lhs_857_ = lean_ctor_get(v_t_802_, 2);
lean_inc_ref(v_lhs_857_);
v_rhs_858_ = lean_ctor_get(v_t_802_, 3);
lean_inc_ref(v_rhs_858_);
lean_dec_ref_known(v_t_802_, 4);
v___x_859_ = lean_apply_4(v_arithShiftRight_812_, v_m_855_, v_n_856_, v_lhs_857_, v_rhs_858_);
return v___x_859_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_casesOn___override___boxed(lean_object* v_motive_860_, lean_object* v_a_861_, lean_object* v_t_862_, lean_object* v_var_863_, lean_object* v_const_864_, lean_object* v_extract_865_, lean_object* v_bin_866_, lean_object* v_un_867_, lean_object* v_append_868_, lean_object* v_replicate_869_, lean_object* v_shiftLeft_870_, lean_object* v_shiftRight_871_, lean_object* v_arithShiftRight_872_){
_start:
{
lean_object* v_res_873_; 
v_res_873_ = l_Std_Tactic_BVDecide_BVExpr_casesOn___override(v_motive_860_, v_a_861_, v_t_862_, v_var_863_, v_const_864_, v_extract_865_, v_bin_866_, v_un_867_, v_append_868_, v_replicate_869_, v_shiftLeft_870_, v_shiftRight_871_, v_arithShiftRight_872_);
lean_dec(v_a_861_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_var___override(lean_object* v_w_874_, lean_object* v_idx_875_){
_start:
{
uint64_t v___x_876_; uint64_t v___x_877_; uint64_t v___x_878_; uint64_t v___x_879_; uint64_t v___x_880_; lean_object* v___x_881_; 
v___x_876_ = 5ULL;
v___x_877_ = lean_uint64_of_nat(v_w_874_);
v___x_878_ = lean_uint64_of_nat(v_idx_875_);
v___x_879_ = lean_uint64_mix_hash(v___x_877_, v___x_878_);
v___x_880_ = lean_uint64_mix_hash(v___x_876_, v___x_879_);
v___x_881_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_881_, 0, v_w_874_);
lean_ctor_set(v___x_881_, 1, v_idx_875_);
lean_ctor_set_uint64(v___x_881_, sizeof(void*)*2, v___x_880_);
return v___x_881_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_const___override(lean_object* v_w_882_, lean_object* v_val_883_){
_start:
{
uint64_t v___x_884_; uint64_t v___x_885_; uint64_t v___x_886_; uint64_t v___x_887_; uint64_t v___x_888_; lean_object* v___x_889_; 
v___x_884_ = 7ULL;
v___x_885_ = lean_uint64_of_nat(v_w_882_);
v___x_886_ = l_BitVec_hash(v_w_882_, v_val_883_);
v___x_887_ = lean_uint64_mix_hash(v___x_885_, v___x_886_);
v___x_888_ = lean_uint64_mix_hash(v___x_884_, v___x_887_);
v___x_889_ = lean_alloc_ctor(1, 2, 8);
lean_ctor_set(v___x_889_, 0, v_w_882_);
lean_ctor_set(v___x_889_, 1, v_val_883_);
lean_ctor_set_uint64(v___x_889_, sizeof(void*)*2, v___x_888_);
return v___x_889_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_extract___override(lean_object* v_w_890_, lean_object* v_start_891_, lean_object* v_len_892_, lean_object* v_expr_893_){
_start:
{
uint64_t v___x_894_; uint64_t v___x_895_; uint64_t v___x_896_; uint64_t v___y_898_; 
v___x_894_ = 11ULL;
v___x_895_ = lean_uint64_of_nat(v_start_891_);
v___x_896_ = lean_uint64_of_nat(v_len_892_);
switch(lean_ptr_tag(v_expr_893_))
{
case 0:
{
uint64_t v_hashCode_903_; 
v_hashCode_903_ = lean_ctor_get_uint64(v_expr_893_, sizeof(void*)*2);
v___y_898_ = v_hashCode_903_;
goto v___jp_897_;
}
case 1:
{
uint64_t v_hashCode_904_; 
v_hashCode_904_ = lean_ctor_get_uint64(v_expr_893_, sizeof(void*)*2);
v___y_898_ = v_hashCode_904_;
goto v___jp_897_;
}
case 3:
{
uint64_t v_hashCode_905_; 
v_hashCode_905_ = lean_ctor_get_uint64(v_expr_893_, sizeof(void*)*3);
v___y_898_ = v_hashCode_905_;
goto v___jp_897_;
}
case 4:
{
uint64_t v_hashCode_906_; 
v_hashCode_906_ = lean_ctor_get_uint64(v_expr_893_, sizeof(void*)*3);
v___y_898_ = v_hashCode_906_;
goto v___jp_897_;
}
case 5:
{
uint64_t v_hashCode_907_; 
v_hashCode_907_ = lean_ctor_get_uint64(v_expr_893_, sizeof(void*)*5);
v___y_898_ = v_hashCode_907_;
goto v___jp_897_;
}
default: 
{
uint64_t v_hashCode_908_; 
v_hashCode_908_ = lean_ctor_get_uint64(v_expr_893_, sizeof(void*)*4);
v___y_898_ = v_hashCode_908_;
goto v___jp_897_;
}
}
v___jp_897_:
{
uint64_t v___x_899_; uint64_t v___x_900_; uint64_t v___x_901_; lean_object* v___x_902_; 
v___x_899_ = lean_uint64_mix_hash(v___x_896_, v___y_898_);
v___x_900_ = lean_uint64_mix_hash(v___x_895_, v___x_899_);
v___x_901_ = lean_uint64_mix_hash(v___x_894_, v___x_900_);
v___x_902_ = lean_alloc_ctor(2, 4, 8);
lean_ctor_set(v___x_902_, 0, v_w_890_);
lean_ctor_set(v___x_902_, 1, v_start_891_);
lean_ctor_set(v___x_902_, 2, v_len_892_);
lean_ctor_set(v___x_902_, 3, v_expr_893_);
lean_ctor_set_uint64(v___x_902_, sizeof(void*)*4, v___x_901_);
return v___x_902_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin___override(lean_object* v_w_909_, lean_object* v_lhs_910_, uint8_t v_op_911_, lean_object* v_rhs_912_){
_start:
{
uint64_t v___x_913_; uint64_t v___x_914_; uint64_t v___y_916_; uint64_t v___y_917_; uint64_t v___y_918_; uint64_t v___y_925_; 
v___x_913_ = 13ULL;
v___x_914_ = lean_uint64_of_nat(v_w_909_);
switch(lean_ptr_tag(v_lhs_910_))
{
case 0:
{
uint64_t v_hashCode_933_; 
v_hashCode_933_ = lean_ctor_get_uint64(v_lhs_910_, sizeof(void*)*2);
v___y_925_ = v_hashCode_933_;
goto v___jp_924_;
}
case 1:
{
uint64_t v_hashCode_934_; 
v_hashCode_934_ = lean_ctor_get_uint64(v_lhs_910_, sizeof(void*)*2);
v___y_925_ = v_hashCode_934_;
goto v___jp_924_;
}
case 3:
{
uint64_t v_hashCode_935_; 
v_hashCode_935_ = lean_ctor_get_uint64(v_lhs_910_, sizeof(void*)*3);
v___y_925_ = v_hashCode_935_;
goto v___jp_924_;
}
case 4:
{
uint64_t v_hashCode_936_; 
v_hashCode_936_ = lean_ctor_get_uint64(v_lhs_910_, sizeof(void*)*3);
v___y_925_ = v_hashCode_936_;
goto v___jp_924_;
}
case 5:
{
uint64_t v_hashCode_937_; 
v_hashCode_937_ = lean_ctor_get_uint64(v_lhs_910_, sizeof(void*)*5);
v___y_925_ = v_hashCode_937_;
goto v___jp_924_;
}
default: 
{
uint64_t v_hashCode_938_; 
v_hashCode_938_ = lean_ctor_get_uint64(v_lhs_910_, sizeof(void*)*4);
v___y_925_ = v_hashCode_938_;
goto v___jp_924_;
}
}
v___jp_915_:
{
uint64_t v___x_919_; uint64_t v___x_920_; uint64_t v___x_921_; uint64_t v___x_922_; lean_object* v___x_923_; 
v___x_919_ = lean_uint64_mix_hash(v___y_916_, v___y_918_);
v___x_920_ = lean_uint64_mix_hash(v___y_917_, v___x_919_);
v___x_921_ = lean_uint64_mix_hash(v___x_914_, v___x_920_);
v___x_922_ = lean_uint64_mix_hash(v___x_913_, v___x_921_);
v___x_923_ = lean_alloc_ctor(3, 3, 9);
lean_ctor_set(v___x_923_, 0, v_w_909_);
lean_ctor_set(v___x_923_, 1, v_lhs_910_);
lean_ctor_set(v___x_923_, 2, v_rhs_912_);
lean_ctor_set_uint64(v___x_923_, sizeof(void*)*3, v___x_922_);
lean_ctor_set_uint8(v___x_923_, sizeof(void*)*3 + 8, v_op_911_);
return v___x_923_;
}
v___jp_924_:
{
uint64_t v___x_926_; 
v___x_926_ = l_Std_Tactic_BVDecide_instHashableBVBinOp_hash(v_op_911_);
switch(lean_ptr_tag(v_rhs_912_))
{
case 0:
{
uint64_t v_hashCode_927_; 
v_hashCode_927_ = lean_ctor_get_uint64(v_rhs_912_, sizeof(void*)*2);
v___y_916_ = v___x_926_;
v___y_917_ = v___y_925_;
v___y_918_ = v_hashCode_927_;
goto v___jp_915_;
}
case 1:
{
uint64_t v_hashCode_928_; 
v_hashCode_928_ = lean_ctor_get_uint64(v_rhs_912_, sizeof(void*)*2);
v___y_916_ = v___x_926_;
v___y_917_ = v___y_925_;
v___y_918_ = v_hashCode_928_;
goto v___jp_915_;
}
case 3:
{
uint64_t v_hashCode_929_; 
v_hashCode_929_ = lean_ctor_get_uint64(v_rhs_912_, sizeof(void*)*3);
v___y_916_ = v___x_926_;
v___y_917_ = v___y_925_;
v___y_918_ = v_hashCode_929_;
goto v___jp_915_;
}
case 4:
{
uint64_t v_hashCode_930_; 
v_hashCode_930_ = lean_ctor_get_uint64(v_rhs_912_, sizeof(void*)*3);
v___y_916_ = v___x_926_;
v___y_917_ = v___y_925_;
v___y_918_ = v_hashCode_930_;
goto v___jp_915_;
}
case 5:
{
uint64_t v_hashCode_931_; 
v_hashCode_931_ = lean_ctor_get_uint64(v_rhs_912_, sizeof(void*)*5);
v___y_916_ = v___x_926_;
v___y_917_ = v___y_925_;
v___y_918_ = v_hashCode_931_;
goto v___jp_915_;
}
default: 
{
uint64_t v_hashCode_932_; 
v_hashCode_932_ = lean_ctor_get_uint64(v_rhs_912_, sizeof(void*)*4);
v___y_916_ = v___x_926_;
v___y_917_ = v___y_925_;
v___y_918_ = v_hashCode_932_;
goto v___jp_915_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_bin___override___boxed(lean_object* v_w_939_, lean_object* v_lhs_940_, lean_object* v_op_941_, lean_object* v_rhs_942_){
_start:
{
uint8_t v_op_boxed_943_; lean_object* v_res_944_; 
v_op_boxed_943_ = lean_unbox(v_op_941_);
v_res_944_ = l_Std_Tactic_BVDecide_BVExpr_bin___override(v_w_939_, v_lhs_940_, v_op_boxed_943_, v_rhs_942_);
return v_res_944_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_un___override(lean_object* v_w_945_, lean_object* v_op_946_, lean_object* v_operand_947_){
_start:
{
uint64_t v___x_948_; uint64_t v___x_949_; uint64_t v___x_950_; uint64_t v___y_952_; 
v___x_948_ = 17ULL;
v___x_949_ = lean_uint64_of_nat(v_w_945_);
v___x_950_ = l_Std_Tactic_BVDecide_instHashableBVUnOp_hash(v_op_946_);
switch(lean_ptr_tag(v_operand_947_))
{
case 0:
{
uint64_t v_hashCode_957_; 
v_hashCode_957_ = lean_ctor_get_uint64(v_operand_947_, sizeof(void*)*2);
v___y_952_ = v_hashCode_957_;
goto v___jp_951_;
}
case 1:
{
uint64_t v_hashCode_958_; 
v_hashCode_958_ = lean_ctor_get_uint64(v_operand_947_, sizeof(void*)*2);
v___y_952_ = v_hashCode_958_;
goto v___jp_951_;
}
case 3:
{
uint64_t v_hashCode_959_; 
v_hashCode_959_ = lean_ctor_get_uint64(v_operand_947_, sizeof(void*)*3);
v___y_952_ = v_hashCode_959_;
goto v___jp_951_;
}
case 4:
{
uint64_t v_hashCode_960_; 
v_hashCode_960_ = lean_ctor_get_uint64(v_operand_947_, sizeof(void*)*3);
v___y_952_ = v_hashCode_960_;
goto v___jp_951_;
}
case 5:
{
uint64_t v_hashCode_961_; 
v_hashCode_961_ = lean_ctor_get_uint64(v_operand_947_, sizeof(void*)*5);
v___y_952_ = v_hashCode_961_;
goto v___jp_951_;
}
default: 
{
uint64_t v_hashCode_962_; 
v_hashCode_962_ = lean_ctor_get_uint64(v_operand_947_, sizeof(void*)*4);
v___y_952_ = v_hashCode_962_;
goto v___jp_951_;
}
}
v___jp_951_:
{
uint64_t v___x_953_; uint64_t v___x_954_; uint64_t v___x_955_; lean_object* v___x_956_; 
v___x_953_ = lean_uint64_mix_hash(v___x_950_, v___y_952_);
v___x_954_ = lean_uint64_mix_hash(v___x_949_, v___x_953_);
v___x_955_ = lean_uint64_mix_hash(v___x_948_, v___x_954_);
v___x_956_ = lean_alloc_ctor(4, 3, 8);
lean_ctor_set(v___x_956_, 0, v_w_945_);
lean_ctor_set(v___x_956_, 1, v_op_946_);
lean_ctor_set(v___x_956_, 2, v_operand_947_);
lean_ctor_set_uint64(v___x_956_, sizeof(void*)*3, v___x_955_);
return v___x_956_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(lean_object* v_l_963_, lean_object* v_r_964_, lean_object* v_w_965_, lean_object* v_lhs_966_, lean_object* v_rhs_967_){
_start:
{
uint64_t v___x_968_; uint64_t v___x_969_; uint64_t v___y_971_; uint64_t v___y_972_; uint64_t v___y_978_; 
v___x_968_ = 19ULL;
v___x_969_ = lean_uint64_of_nat(v_w_965_);
switch(lean_ptr_tag(v_lhs_966_))
{
case 0:
{
uint64_t v_hashCode_985_; 
v_hashCode_985_ = lean_ctor_get_uint64(v_lhs_966_, sizeof(void*)*2);
v___y_978_ = v_hashCode_985_;
goto v___jp_977_;
}
case 1:
{
uint64_t v_hashCode_986_; 
v_hashCode_986_ = lean_ctor_get_uint64(v_lhs_966_, sizeof(void*)*2);
v___y_978_ = v_hashCode_986_;
goto v___jp_977_;
}
case 3:
{
uint64_t v_hashCode_987_; 
v_hashCode_987_ = lean_ctor_get_uint64(v_lhs_966_, sizeof(void*)*3);
v___y_978_ = v_hashCode_987_;
goto v___jp_977_;
}
case 4:
{
uint64_t v_hashCode_988_; 
v_hashCode_988_ = lean_ctor_get_uint64(v_lhs_966_, sizeof(void*)*3);
v___y_978_ = v_hashCode_988_;
goto v___jp_977_;
}
case 5:
{
uint64_t v_hashCode_989_; 
v_hashCode_989_ = lean_ctor_get_uint64(v_lhs_966_, sizeof(void*)*5);
v___y_978_ = v_hashCode_989_;
goto v___jp_977_;
}
default: 
{
uint64_t v_hashCode_990_; 
v_hashCode_990_ = lean_ctor_get_uint64(v_lhs_966_, sizeof(void*)*4);
v___y_978_ = v_hashCode_990_;
goto v___jp_977_;
}
}
v___jp_970_:
{
uint64_t v___x_973_; uint64_t v___x_974_; uint64_t v___x_975_; lean_object* v___x_976_; 
v___x_973_ = lean_uint64_mix_hash(v___y_971_, v___y_972_);
v___x_974_ = lean_uint64_mix_hash(v___x_969_, v___x_973_);
v___x_975_ = lean_uint64_mix_hash(v___x_968_, v___x_974_);
v___x_976_ = lean_alloc_ctor(5, 5, 8);
lean_ctor_set(v___x_976_, 0, v_l_963_);
lean_ctor_set(v___x_976_, 1, v_r_964_);
lean_ctor_set(v___x_976_, 2, v_w_965_);
lean_ctor_set(v___x_976_, 3, v_lhs_966_);
lean_ctor_set(v___x_976_, 4, v_rhs_967_);
lean_ctor_set_uint64(v___x_976_, sizeof(void*)*5, v___x_975_);
return v___x_976_;
}
v___jp_977_:
{
switch(lean_ptr_tag(v_rhs_967_))
{
case 0:
{
uint64_t v_hashCode_979_; 
v_hashCode_979_ = lean_ctor_get_uint64(v_rhs_967_, sizeof(void*)*2);
v___y_971_ = v___y_978_;
v___y_972_ = v_hashCode_979_;
goto v___jp_970_;
}
case 1:
{
uint64_t v_hashCode_980_; 
v_hashCode_980_ = lean_ctor_get_uint64(v_rhs_967_, sizeof(void*)*2);
v___y_971_ = v___y_978_;
v___y_972_ = v_hashCode_980_;
goto v___jp_970_;
}
case 3:
{
uint64_t v_hashCode_981_; 
v_hashCode_981_ = lean_ctor_get_uint64(v_rhs_967_, sizeof(void*)*3);
v___y_971_ = v___y_978_;
v___y_972_ = v_hashCode_981_;
goto v___jp_970_;
}
case 4:
{
uint64_t v_hashCode_982_; 
v_hashCode_982_ = lean_ctor_get_uint64(v_rhs_967_, sizeof(void*)*3);
v___y_971_ = v___y_978_;
v___y_972_ = v_hashCode_982_;
goto v___jp_970_;
}
case 5:
{
uint64_t v_hashCode_983_; 
v_hashCode_983_ = lean_ctor_get_uint64(v_rhs_967_, sizeof(void*)*5);
v___y_971_ = v___y_978_;
v___y_972_ = v_hashCode_983_;
goto v___jp_970_;
}
default: 
{
uint64_t v_hashCode_984_; 
v_hashCode_984_ = lean_ctor_get_uint64(v_rhs_967_, sizeof(void*)*4);
v___y_971_ = v___y_978_;
v___y_972_ = v_hashCode_984_;
goto v___jp_970_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_append___override(lean_object* v_l_991_, lean_object* v_r_992_, lean_object* v_w_993_, lean_object* v_lhs_994_, lean_object* v_rhs_995_, lean_object* v_h_996_){
_start:
{
lean_object* v___x_997_; 
v___x_997_ = l_Std_Tactic_BVDecide_BVExpr_append___override___redArg(v_l_991_, v_r_992_, v_w_993_, v_lhs_994_, v_rhs_995_);
return v___x_997_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(lean_object* v_w_998_, lean_object* v_w_x27_999_, lean_object* v_n_1000_, lean_object* v_expr_1001_){
_start:
{
uint64_t v___x_1002_; uint64_t v___x_1003_; uint64_t v___x_1004_; uint64_t v___y_1006_; 
v___x_1002_ = 23ULL;
v___x_1003_ = lean_uint64_of_nat(v_w_x27_999_);
v___x_1004_ = lean_uint64_of_nat(v_n_1000_);
switch(lean_ptr_tag(v_expr_1001_))
{
case 0:
{
uint64_t v_hashCode_1011_; 
v_hashCode_1011_ = lean_ctor_get_uint64(v_expr_1001_, sizeof(void*)*2);
v___y_1006_ = v_hashCode_1011_;
goto v___jp_1005_;
}
case 1:
{
uint64_t v_hashCode_1012_; 
v_hashCode_1012_ = lean_ctor_get_uint64(v_expr_1001_, sizeof(void*)*2);
v___y_1006_ = v_hashCode_1012_;
goto v___jp_1005_;
}
case 3:
{
uint64_t v_hashCode_1013_; 
v_hashCode_1013_ = lean_ctor_get_uint64(v_expr_1001_, sizeof(void*)*3);
v___y_1006_ = v_hashCode_1013_;
goto v___jp_1005_;
}
case 4:
{
uint64_t v_hashCode_1014_; 
v_hashCode_1014_ = lean_ctor_get_uint64(v_expr_1001_, sizeof(void*)*3);
v___y_1006_ = v_hashCode_1014_;
goto v___jp_1005_;
}
case 5:
{
uint64_t v_hashCode_1015_; 
v_hashCode_1015_ = lean_ctor_get_uint64(v_expr_1001_, sizeof(void*)*5);
v___y_1006_ = v_hashCode_1015_;
goto v___jp_1005_;
}
default: 
{
uint64_t v_hashCode_1016_; 
v_hashCode_1016_ = lean_ctor_get_uint64(v_expr_1001_, sizeof(void*)*4);
v___y_1006_ = v_hashCode_1016_;
goto v___jp_1005_;
}
}
v___jp_1005_:
{
uint64_t v___x_1007_; uint64_t v___x_1008_; uint64_t v___x_1009_; lean_object* v___x_1010_; 
v___x_1007_ = lean_uint64_mix_hash(v___x_1004_, v___y_1006_);
v___x_1008_ = lean_uint64_mix_hash(v___x_1003_, v___x_1007_);
v___x_1009_ = lean_uint64_mix_hash(v___x_1002_, v___x_1008_);
v___x_1010_ = lean_alloc_ctor(6, 4, 8);
lean_ctor_set(v___x_1010_, 0, v_w_998_);
lean_ctor_set(v___x_1010_, 1, v_w_x27_999_);
lean_ctor_set(v___x_1010_, 2, v_n_1000_);
lean_ctor_set(v___x_1010_, 3, v_expr_1001_);
lean_ctor_set_uint64(v___x_1010_, sizeof(void*)*4, v___x_1009_);
return v___x_1010_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_replicate___override(lean_object* v_w_1017_, lean_object* v_w_x27_1018_, lean_object* v_n_1019_, lean_object* v_expr_1020_, lean_object* v_h_1021_){
_start:
{
lean_object* v___x_1022_; 
v___x_1022_ = l_Std_Tactic_BVDecide_BVExpr_replicate___override___redArg(v_w_1017_, v_w_x27_1018_, v_n_1019_, v_expr_1020_);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftLeft___override(lean_object* v_m_1023_, lean_object* v_n_1024_, lean_object* v_lhs_1025_, lean_object* v_rhs_1026_){
_start:
{
uint64_t v___x_1027_; uint64_t v___x_1028_; uint64_t v___y_1030_; uint64_t v___y_1031_; uint64_t v___y_1037_; 
v___x_1027_ = 29ULL;
v___x_1028_ = lean_uint64_of_nat(v_m_1023_);
switch(lean_ptr_tag(v_lhs_1025_))
{
case 0:
{
uint64_t v_hashCode_1044_; 
v_hashCode_1044_ = lean_ctor_get_uint64(v_lhs_1025_, sizeof(void*)*2);
v___y_1037_ = v_hashCode_1044_;
goto v___jp_1036_;
}
case 1:
{
uint64_t v_hashCode_1045_; 
v_hashCode_1045_ = lean_ctor_get_uint64(v_lhs_1025_, sizeof(void*)*2);
v___y_1037_ = v_hashCode_1045_;
goto v___jp_1036_;
}
case 3:
{
uint64_t v_hashCode_1046_; 
v_hashCode_1046_ = lean_ctor_get_uint64(v_lhs_1025_, sizeof(void*)*3);
v___y_1037_ = v_hashCode_1046_;
goto v___jp_1036_;
}
case 4:
{
uint64_t v_hashCode_1047_; 
v_hashCode_1047_ = lean_ctor_get_uint64(v_lhs_1025_, sizeof(void*)*3);
v___y_1037_ = v_hashCode_1047_;
goto v___jp_1036_;
}
case 5:
{
uint64_t v_hashCode_1048_; 
v_hashCode_1048_ = lean_ctor_get_uint64(v_lhs_1025_, sizeof(void*)*5);
v___y_1037_ = v_hashCode_1048_;
goto v___jp_1036_;
}
default: 
{
uint64_t v_hashCode_1049_; 
v_hashCode_1049_ = lean_ctor_get_uint64(v_lhs_1025_, sizeof(void*)*4);
v___y_1037_ = v_hashCode_1049_;
goto v___jp_1036_;
}
}
v___jp_1029_:
{
uint64_t v___x_1032_; uint64_t v___x_1033_; uint64_t v___x_1034_; lean_object* v___x_1035_; 
v___x_1032_ = lean_uint64_mix_hash(v___y_1030_, v___y_1031_);
v___x_1033_ = lean_uint64_mix_hash(v___x_1028_, v___x_1032_);
v___x_1034_ = lean_uint64_mix_hash(v___x_1027_, v___x_1033_);
v___x_1035_ = lean_alloc_ctor(7, 4, 8);
lean_ctor_set(v___x_1035_, 0, v_m_1023_);
lean_ctor_set(v___x_1035_, 1, v_n_1024_);
lean_ctor_set(v___x_1035_, 2, v_lhs_1025_);
lean_ctor_set(v___x_1035_, 3, v_rhs_1026_);
lean_ctor_set_uint64(v___x_1035_, sizeof(void*)*4, v___x_1034_);
return v___x_1035_;
}
v___jp_1036_:
{
switch(lean_ptr_tag(v_rhs_1026_))
{
case 0:
{
uint64_t v_hashCode_1038_; 
v_hashCode_1038_ = lean_ctor_get_uint64(v_rhs_1026_, sizeof(void*)*2);
v___y_1030_ = v___y_1037_;
v___y_1031_ = v_hashCode_1038_;
goto v___jp_1029_;
}
case 1:
{
uint64_t v_hashCode_1039_; 
v_hashCode_1039_ = lean_ctor_get_uint64(v_rhs_1026_, sizeof(void*)*2);
v___y_1030_ = v___y_1037_;
v___y_1031_ = v_hashCode_1039_;
goto v___jp_1029_;
}
case 3:
{
uint64_t v_hashCode_1040_; 
v_hashCode_1040_ = lean_ctor_get_uint64(v_rhs_1026_, sizeof(void*)*3);
v___y_1030_ = v___y_1037_;
v___y_1031_ = v_hashCode_1040_;
goto v___jp_1029_;
}
case 4:
{
uint64_t v_hashCode_1041_; 
v_hashCode_1041_ = lean_ctor_get_uint64(v_rhs_1026_, sizeof(void*)*3);
v___y_1030_ = v___y_1037_;
v___y_1031_ = v_hashCode_1041_;
goto v___jp_1029_;
}
case 5:
{
uint64_t v_hashCode_1042_; 
v_hashCode_1042_ = lean_ctor_get_uint64(v_rhs_1026_, sizeof(void*)*5);
v___y_1030_ = v___y_1037_;
v___y_1031_ = v_hashCode_1042_;
goto v___jp_1029_;
}
default: 
{
uint64_t v_hashCode_1043_; 
v_hashCode_1043_ = lean_ctor_get_uint64(v_rhs_1026_, sizeof(void*)*4);
v___y_1030_ = v___y_1037_;
v___y_1031_ = v_hashCode_1043_;
goto v___jp_1029_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_shiftRight___override(lean_object* v_m_1050_, lean_object* v_n_1051_, lean_object* v_lhs_1052_, lean_object* v_rhs_1053_){
_start:
{
uint64_t v___x_1054_; uint64_t v___x_1055_; uint64_t v___y_1057_; uint64_t v___y_1058_; uint64_t v___y_1064_; 
v___x_1054_ = 31ULL;
v___x_1055_ = lean_uint64_of_nat(v_m_1050_);
switch(lean_ptr_tag(v_lhs_1052_))
{
case 0:
{
uint64_t v_hashCode_1071_; 
v_hashCode_1071_ = lean_ctor_get_uint64(v_lhs_1052_, sizeof(void*)*2);
v___y_1064_ = v_hashCode_1071_;
goto v___jp_1063_;
}
case 1:
{
uint64_t v_hashCode_1072_; 
v_hashCode_1072_ = lean_ctor_get_uint64(v_lhs_1052_, sizeof(void*)*2);
v___y_1064_ = v_hashCode_1072_;
goto v___jp_1063_;
}
case 3:
{
uint64_t v_hashCode_1073_; 
v_hashCode_1073_ = lean_ctor_get_uint64(v_lhs_1052_, sizeof(void*)*3);
v___y_1064_ = v_hashCode_1073_;
goto v___jp_1063_;
}
case 4:
{
uint64_t v_hashCode_1074_; 
v_hashCode_1074_ = lean_ctor_get_uint64(v_lhs_1052_, sizeof(void*)*3);
v___y_1064_ = v_hashCode_1074_;
goto v___jp_1063_;
}
case 5:
{
uint64_t v_hashCode_1075_; 
v_hashCode_1075_ = lean_ctor_get_uint64(v_lhs_1052_, sizeof(void*)*5);
v___y_1064_ = v_hashCode_1075_;
goto v___jp_1063_;
}
default: 
{
uint64_t v_hashCode_1076_; 
v_hashCode_1076_ = lean_ctor_get_uint64(v_lhs_1052_, sizeof(void*)*4);
v___y_1064_ = v_hashCode_1076_;
goto v___jp_1063_;
}
}
v___jp_1056_:
{
uint64_t v___x_1059_; uint64_t v___x_1060_; uint64_t v___x_1061_; lean_object* v___x_1062_; 
v___x_1059_ = lean_uint64_mix_hash(v___y_1057_, v___y_1058_);
v___x_1060_ = lean_uint64_mix_hash(v___x_1055_, v___x_1059_);
v___x_1061_ = lean_uint64_mix_hash(v___x_1054_, v___x_1060_);
v___x_1062_ = lean_alloc_ctor(8, 4, 8);
lean_ctor_set(v___x_1062_, 0, v_m_1050_);
lean_ctor_set(v___x_1062_, 1, v_n_1051_);
lean_ctor_set(v___x_1062_, 2, v_lhs_1052_);
lean_ctor_set(v___x_1062_, 3, v_rhs_1053_);
lean_ctor_set_uint64(v___x_1062_, sizeof(void*)*4, v___x_1061_);
return v___x_1062_;
}
v___jp_1063_:
{
switch(lean_ptr_tag(v_rhs_1053_))
{
case 0:
{
uint64_t v_hashCode_1065_; 
v_hashCode_1065_ = lean_ctor_get_uint64(v_rhs_1053_, sizeof(void*)*2);
v___y_1057_ = v___y_1064_;
v___y_1058_ = v_hashCode_1065_;
goto v___jp_1056_;
}
case 1:
{
uint64_t v_hashCode_1066_; 
v_hashCode_1066_ = lean_ctor_get_uint64(v_rhs_1053_, sizeof(void*)*2);
v___y_1057_ = v___y_1064_;
v___y_1058_ = v_hashCode_1066_;
goto v___jp_1056_;
}
case 3:
{
uint64_t v_hashCode_1067_; 
v_hashCode_1067_ = lean_ctor_get_uint64(v_rhs_1053_, sizeof(void*)*3);
v___y_1057_ = v___y_1064_;
v___y_1058_ = v_hashCode_1067_;
goto v___jp_1056_;
}
case 4:
{
uint64_t v_hashCode_1068_; 
v_hashCode_1068_ = lean_ctor_get_uint64(v_rhs_1053_, sizeof(void*)*3);
v___y_1057_ = v___y_1064_;
v___y_1058_ = v_hashCode_1068_;
goto v___jp_1056_;
}
case 5:
{
uint64_t v_hashCode_1069_; 
v_hashCode_1069_ = lean_ctor_get_uint64(v_rhs_1053_, sizeof(void*)*5);
v___y_1057_ = v___y_1064_;
v___y_1058_ = v_hashCode_1069_;
goto v___jp_1056_;
}
default: 
{
uint64_t v_hashCode_1070_; 
v_hashCode_1070_ = lean_ctor_get_uint64(v_rhs_1053_, sizeof(void*)*4);
v___y_1057_ = v___y_1064_;
v___y_1058_ = v_hashCode_1070_;
goto v___jp_1056_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_arithShiftRight___override(lean_object* v_m_1077_, lean_object* v_n_1078_, lean_object* v_lhs_1079_, lean_object* v_rhs_1080_){
_start:
{
uint64_t v___x_1081_; uint64_t v___x_1082_; uint64_t v___y_1084_; uint64_t v___y_1085_; uint64_t v___y_1091_; 
v___x_1081_ = 37ULL;
v___x_1082_ = lean_uint64_of_nat(v_m_1077_);
switch(lean_ptr_tag(v_lhs_1079_))
{
case 0:
{
uint64_t v_hashCode_1098_; 
v_hashCode_1098_ = lean_ctor_get_uint64(v_lhs_1079_, sizeof(void*)*2);
v___y_1091_ = v_hashCode_1098_;
goto v___jp_1090_;
}
case 1:
{
uint64_t v_hashCode_1099_; 
v_hashCode_1099_ = lean_ctor_get_uint64(v_lhs_1079_, sizeof(void*)*2);
v___y_1091_ = v_hashCode_1099_;
goto v___jp_1090_;
}
case 3:
{
uint64_t v_hashCode_1100_; 
v_hashCode_1100_ = lean_ctor_get_uint64(v_lhs_1079_, sizeof(void*)*3);
v___y_1091_ = v_hashCode_1100_;
goto v___jp_1090_;
}
case 4:
{
uint64_t v_hashCode_1101_; 
v_hashCode_1101_ = lean_ctor_get_uint64(v_lhs_1079_, sizeof(void*)*3);
v___y_1091_ = v_hashCode_1101_;
goto v___jp_1090_;
}
case 5:
{
uint64_t v_hashCode_1102_; 
v_hashCode_1102_ = lean_ctor_get_uint64(v_lhs_1079_, sizeof(void*)*5);
v___y_1091_ = v_hashCode_1102_;
goto v___jp_1090_;
}
default: 
{
uint64_t v_hashCode_1103_; 
v_hashCode_1103_ = lean_ctor_get_uint64(v_lhs_1079_, sizeof(void*)*4);
v___y_1091_ = v_hashCode_1103_;
goto v___jp_1090_;
}
}
v___jp_1083_:
{
uint64_t v___x_1086_; uint64_t v___x_1087_; uint64_t v___x_1088_; lean_object* v___x_1089_; 
v___x_1086_ = lean_uint64_mix_hash(v___y_1084_, v___y_1085_);
v___x_1087_ = lean_uint64_mix_hash(v___x_1082_, v___x_1086_);
v___x_1088_ = lean_uint64_mix_hash(v___x_1081_, v___x_1087_);
v___x_1089_ = lean_alloc_ctor(9, 4, 8);
lean_ctor_set(v___x_1089_, 0, v_m_1077_);
lean_ctor_set(v___x_1089_, 1, v_n_1078_);
lean_ctor_set(v___x_1089_, 2, v_lhs_1079_);
lean_ctor_set(v___x_1089_, 3, v_rhs_1080_);
lean_ctor_set_uint64(v___x_1089_, sizeof(void*)*4, v___x_1088_);
return v___x_1089_;
}
v___jp_1090_:
{
switch(lean_ptr_tag(v_rhs_1080_))
{
case 0:
{
uint64_t v_hashCode_1092_; 
v_hashCode_1092_ = lean_ctor_get_uint64(v_rhs_1080_, sizeof(void*)*2);
v___y_1084_ = v___y_1091_;
v___y_1085_ = v_hashCode_1092_;
goto v___jp_1083_;
}
case 1:
{
uint64_t v_hashCode_1093_; 
v_hashCode_1093_ = lean_ctor_get_uint64(v_rhs_1080_, sizeof(void*)*2);
v___y_1084_ = v___y_1091_;
v___y_1085_ = v_hashCode_1093_;
goto v___jp_1083_;
}
case 3:
{
uint64_t v_hashCode_1094_; 
v_hashCode_1094_ = lean_ctor_get_uint64(v_rhs_1080_, sizeof(void*)*3);
v___y_1084_ = v___y_1091_;
v___y_1085_ = v_hashCode_1094_;
goto v___jp_1083_;
}
case 4:
{
uint64_t v_hashCode_1095_; 
v_hashCode_1095_ = lean_ctor_get_uint64(v_rhs_1080_, sizeof(void*)*3);
v___y_1084_ = v___y_1091_;
v___y_1085_ = v_hashCode_1095_;
goto v___jp_1083_;
}
case 5:
{
uint64_t v_hashCode_1096_; 
v_hashCode_1096_ = lean_ctor_get_uint64(v_rhs_1080_, sizeof(void*)*5);
v___y_1084_ = v___y_1091_;
v___y_1085_ = v_hashCode_1096_;
goto v___jp_1083_;
}
default: 
{
uint64_t v_hashCode_1097_; 
v_hashCode_1097_ = lean_ctor_get_uint64(v_rhs_1080_, sizeof(void*)*4);
v___y_1084_ = v___y_1091_;
v___y_1085_ = v_hashCode_1097_;
goto v___jp_1083_;
}
}
}
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVExpr_hashCode___override___redArg(lean_object* v_x_1104_){
_start:
{
switch(lean_ptr_tag(v_x_1104_))
{
case 0:
{
uint64_t v_hashCode_1105_; 
v_hashCode_1105_ = lean_ctor_get_uint64(v_x_1104_, sizeof(void*)*2);
return v_hashCode_1105_;
}
case 1:
{
uint64_t v_hashCode_1106_; 
v_hashCode_1106_ = lean_ctor_get_uint64(v_x_1104_, sizeof(void*)*2);
return v_hashCode_1106_;
}
case 3:
{
uint64_t v_hashCode_1107_; 
v_hashCode_1107_ = lean_ctor_get_uint64(v_x_1104_, sizeof(void*)*3);
return v_hashCode_1107_;
}
case 4:
{
uint64_t v_hashCode_1108_; 
v_hashCode_1108_ = lean_ctor_get_uint64(v_x_1104_, sizeof(void*)*3);
return v_hashCode_1108_;
}
case 5:
{
uint64_t v_hashCode_1109_; 
v_hashCode_1109_ = lean_ctor_get_uint64(v_x_1104_, sizeof(void*)*5);
return v_hashCode_1109_;
}
default: 
{
uint64_t v_hashCode_1110_; 
v_hashCode_1110_ = lean_ctor_get_uint64(v_x_1104_, sizeof(void*)*4);
return v_hashCode_1110_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_hashCode___override___redArg___boxed(lean_object* v_x_1111_){
_start:
{
uint64_t v_res_1112_; lean_object* v_r_1113_; 
v_res_1112_ = l_Std_Tactic_BVDecide_BVExpr_hashCode___override___redArg(v_x_1111_);
lean_dec_ref(v_x_1111_);
v_r_1113_ = lean_box_uint64(v_res_1112_);
return v_r_1113_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVExpr_hashCode___override(lean_object* v_a_1114_, lean_object* v_x_1115_){
_start:
{
switch(lean_ptr_tag(v_x_1115_))
{
case 0:
{
uint64_t v_hashCode_1116_; 
v_hashCode_1116_ = lean_ctor_get_uint64(v_x_1115_, sizeof(void*)*2);
return v_hashCode_1116_;
}
case 1:
{
uint64_t v_hashCode_1117_; 
v_hashCode_1117_ = lean_ctor_get_uint64(v_x_1115_, sizeof(void*)*2);
return v_hashCode_1117_;
}
case 3:
{
uint64_t v_hashCode_1118_; 
v_hashCode_1118_ = lean_ctor_get_uint64(v_x_1115_, sizeof(void*)*3);
return v_hashCode_1118_;
}
case 4:
{
uint64_t v_hashCode_1119_; 
v_hashCode_1119_ = lean_ctor_get_uint64(v_x_1115_, sizeof(void*)*3);
return v_hashCode_1119_;
}
case 5:
{
uint64_t v_hashCode_1120_; 
v_hashCode_1120_ = lean_ctor_get_uint64(v_x_1115_, sizeof(void*)*5);
return v_hashCode_1120_;
}
default: 
{
uint64_t v_hashCode_1121_; 
v_hashCode_1121_ = lean_ctor_get_uint64(v_x_1115_, sizeof(void*)*4);
return v_hashCode_1121_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_hashCode___override___boxed(lean_object* v_a_1122_, lean_object* v_x_1123_){
_start:
{
uint64_t v_res_1124_; lean_object* v_r_1125_; 
v_res_1124_ = l_Std_Tactic_BVDecide_BVExpr_hashCode___override(v_a_1122_, v_x_1123_);
lean_dec_ref(v_x_1123_);
lean_dec(v_a_1122_);
v_r_1125_ = lean_box_uint64(v_res_1124_);
return v_r_1125_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___lam__0(lean_object* v_expr_1126_){
_start:
{
switch(lean_ptr_tag(v_expr_1126_))
{
case 0:
{
uint64_t v_hashCode_1127_; 
v_hashCode_1127_ = lean_ctor_get_uint64(v_expr_1126_, sizeof(void*)*2);
return v_hashCode_1127_;
}
case 1:
{
uint64_t v_hashCode_1128_; 
v_hashCode_1128_ = lean_ctor_get_uint64(v_expr_1126_, sizeof(void*)*2);
return v_hashCode_1128_;
}
case 3:
{
uint64_t v_hashCode_1129_; 
v_hashCode_1129_ = lean_ctor_get_uint64(v_expr_1126_, sizeof(void*)*3);
return v_hashCode_1129_;
}
case 4:
{
uint64_t v_hashCode_1130_; 
v_hashCode_1130_ = lean_ctor_get_uint64(v_expr_1126_, sizeof(void*)*3);
return v_hashCode_1130_;
}
case 5:
{
uint64_t v_hashCode_1131_; 
v_hashCode_1131_ = lean_ctor_get_uint64(v_expr_1126_, sizeof(void*)*5);
return v_hashCode_1131_;
}
default: 
{
uint64_t v_hashCode_1132_; 
v_hashCode_1132_ = lean_ctor_get_uint64(v_expr_1126_, sizeof(void*)*4);
return v_hashCode_1132_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___lam__0___boxed(lean_object* v_expr_1133_){
_start:
{
uint64_t v_res_1134_; lean_object* v_r_1135_; 
v_res_1134_ = l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___lam__0(v_expr_1133_);
lean_dec_ref(v_expr_1133_);
v_r_1135_ = lean_box_uint64(v_res_1134_);
return v_r_1135_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg(){
_start:
{
lean_object* v___f_1138_; 
v___f_1138_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___closed__0));
return v___f_1138_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___boxed(lean_object* v___dummy_1139_){
_start:
{
lean_object* v_res_1140_; 
v_res_1140_ = l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg();
return v_res_1140_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable(lean_object* v_w_1141_){
_start:
{
lean_object* v___f_1142_; 
v___f_1142_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_instHashable___redArg___closed__0));
return v___f_1142_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashable___boxed(lean_object* v_w_1143_){
_start:
{
lean_object* v_res_1144_; 
v_res_1144_ = l_Std_Tactic_BVDecide_BVExpr_instHashable(v_w_1143_);
lean_dec(v_w_1143_);
return v_res_1144_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe___redArg(lean_object* v_a_1145_, lean_object* v_b_1146_, lean_object* v_k_1147_){
_start:
{
size_t v___x_1148_; size_t v___x_1149_; uint8_t v___x_1150_; 
v___x_1148_ = lean_ptr_addr(v_a_1145_);
v___x_1149_ = lean_ptr_addr(v_b_1146_);
v___x_1150_ = lean_usize_dec_eq(v___x_1148_, v___x_1149_);
if (v___x_1150_ == 0)
{
lean_object* v___x_1151_; lean_object* v___x_1152_; uint8_t v___x_1153_; 
v___x_1151_ = lean_box(0);
v___x_1152_ = lean_apply_1(v_k_1147_, v___x_1151_);
v___x_1153_ = lean_unbox(v___x_1152_);
return v___x_1153_;
}
else
{
lean_dec_ref(v_k_1147_);
return v___x_1150_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe___redArg___boxed(lean_object* v_a_1154_, lean_object* v_b_1155_, lean_object* v_k_1156_){
_start:
{
uint8_t v_res_1157_; lean_object* v_r_1158_; 
v_res_1157_ = l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe___redArg(v_a_1154_, v_b_1155_, v_k_1156_);
lean_dec_ref(v_b_1155_);
lean_dec_ref(v_a_1154_);
v_r_1158_ = lean_box(v_res_1157_);
return v_r_1158_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe(lean_object* v_w_1159_, lean_object* v_a_1160_, lean_object* v_b_1161_, lean_object* v_k_1162_, lean_object* v_h_1163_){
_start:
{
size_t v___x_1164_; size_t v___x_1165_; uint8_t v___x_1166_; 
v___x_1164_ = lean_ptr_addr(v_a_1160_);
v___x_1165_ = lean_ptr_addr(v_b_1161_);
v___x_1166_ = lean_usize_dec_eq(v___x_1164_, v___x_1165_);
if (v___x_1166_ == 0)
{
lean_object* v___x_1167_; lean_object* v___x_1168_; uint8_t v___x_1169_; 
v___x_1167_ = lean_box(0);
v___x_1168_ = lean_apply_1(v_k_1162_, v___x_1167_);
v___x_1169_ = lean_unbox(v___x_1168_);
return v___x_1169_;
}
else
{
lean_dec_ref(v_k_1162_);
return v___x_1166_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe___boxed(lean_object* v_w_1170_, lean_object* v_a_1171_, lean_object* v_b_1172_, lean_object* v_k_1173_, lean_object* v_h_1174_){
_start:
{
uint8_t v_res_1175_; lean_object* v_r_1176_; 
v_res_1175_ = l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVExpr_withPtrEqUnsafe(v_w_1170_, v_a_1171_, v_b_1172_, v_k_1173_, v_h_1174_);
lean_dec_ref(v_b_1172_);
lean_dec_ref(v_a_1171_);
lean_dec(v_w_1170_);
v_r_1176_ = lean_box(v_res_1175_);
return v_r_1176_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(lean_object* v_l_1177_, lean_object* v_r_1178_){
_start:
{
size_t v___x_1179_; size_t v___x_1180_; uint8_t v___x_1181_; uint64_t v___y_1183_; uint64_t v___y_1184_; uint64_t v___y_1269_; 
v___x_1179_ = lean_ptr_addr(v_l_1177_);
v___x_1180_ = lean_ptr_addr(v_r_1178_);
v___x_1181_ = lean_usize_dec_eq(v___x_1179_, v___x_1180_);
if (v___x_1181_ == 0)
{
switch(lean_ptr_tag(v_l_1177_))
{
case 0:
{
uint64_t v_hashCode_1276_; 
v_hashCode_1276_ = lean_ctor_get_uint64(v_l_1177_, sizeof(void*)*2);
v___y_1269_ = v_hashCode_1276_;
goto v___jp_1268_;
}
case 1:
{
uint64_t v_hashCode_1277_; 
v_hashCode_1277_ = lean_ctor_get_uint64(v_l_1177_, sizeof(void*)*2);
v___y_1269_ = v_hashCode_1277_;
goto v___jp_1268_;
}
case 3:
{
uint64_t v_hashCode_1278_; 
v_hashCode_1278_ = lean_ctor_get_uint64(v_l_1177_, sizeof(void*)*3);
v___y_1269_ = v_hashCode_1278_;
goto v___jp_1268_;
}
case 4:
{
uint64_t v_hashCode_1279_; 
v_hashCode_1279_ = lean_ctor_get_uint64(v_l_1177_, sizeof(void*)*3);
v___y_1269_ = v_hashCode_1279_;
goto v___jp_1268_;
}
case 5:
{
uint64_t v_hashCode_1280_; 
v_hashCode_1280_ = lean_ctor_get_uint64(v_l_1177_, sizeof(void*)*5);
v___y_1269_ = v_hashCode_1280_;
goto v___jp_1268_;
}
default: 
{
uint64_t v_hashCode_1281_; 
v_hashCode_1281_ = lean_ctor_get_uint64(v_l_1177_, sizeof(void*)*4);
v___y_1269_ = v_hashCode_1281_;
goto v___jp_1268_;
}
}
}
else
{
return v___x_1181_;
}
v___jp_1182_:
{
uint8_t v___x_1185_; 
v___x_1185_ = lean_uint64_dec_eq(v___y_1183_, v___y_1184_);
if (v___x_1185_ == 0)
{
return v___x_1181_;
}
else
{
switch(lean_ptr_tag(v_l_1177_))
{
case 0:
{
if (lean_ptr_tag(v_r_1178_) == 0)
{
lean_object* v_idx_1186_; lean_object* v_idx_1187_; uint8_t v___x_1188_; 
v_idx_1186_ = lean_ctor_get(v_l_1177_, 1);
v_idx_1187_ = lean_ctor_get(v_r_1178_, 1);
v___x_1188_ = lean_nat_dec_eq(v_idx_1186_, v_idx_1187_);
return v___x_1188_;
}
else
{
return v___x_1181_;
}
}
case 1:
{
if (lean_ptr_tag(v_r_1178_) == 1)
{
lean_object* v_val_1189_; lean_object* v_val_1190_; uint8_t v___x_1191_; 
v_val_1189_ = lean_ctor_get(v_l_1177_, 1);
v_val_1190_ = lean_ctor_get(v_r_1178_, 1);
v___x_1191_ = lean_nat_dec_eq(v_val_1189_, v_val_1190_);
return v___x_1191_;
}
else
{
return v___x_1181_;
}
}
case 2:
{
if (lean_ptr_tag(v_r_1178_) == 2)
{
lean_object* v_w_1192_; lean_object* v_start_1193_; lean_object* v_expr_1194_; lean_object* v_w_1195_; lean_object* v_start_1196_; lean_object* v_expr_1197_; uint8_t v___x_1198_; 
v_w_1192_ = lean_ctor_get(v_l_1177_, 0);
v_start_1193_ = lean_ctor_get(v_l_1177_, 1);
v_expr_1194_ = lean_ctor_get(v_l_1177_, 3);
v_w_1195_ = lean_ctor_get(v_r_1178_, 0);
v_start_1196_ = lean_ctor_get(v_r_1178_, 1);
v_expr_1197_ = lean_ctor_get(v_r_1178_, 3);
v___x_1198_ = lean_nat_dec_eq(v_w_1192_, v_w_1195_);
if (v___x_1198_ == 0)
{
return v___x_1181_;
}
else
{
uint8_t v___x_1199_; 
v___x_1199_ = lean_nat_dec_eq(v_start_1193_, v_start_1196_);
if (v___x_1199_ == 0)
{
return v___x_1199_;
}
else
{
uint8_t v_decide_1200_; 
v_decide_1200_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_expr_1194_, v_expr_1197_);
if (v_decide_1200_ == 0)
{
return v___x_1181_;
}
else
{
return v___x_1199_;
}
}
}
}
else
{
return v___x_1181_;
}
}
case 3:
{
if (lean_ptr_tag(v_r_1178_) == 3)
{
lean_object* v_lhs_1201_; uint8_t v_op_1202_; lean_object* v_rhs_1203_; lean_object* v_lhs_1204_; uint8_t v_op_1205_; lean_object* v_rhs_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; uint8_t v___x_1211_; 
v_lhs_1201_ = lean_ctor_get(v_l_1177_, 1);
v_op_1202_ = lean_ctor_get_uint8(v_l_1177_, sizeof(void*)*3 + 8);
v_rhs_1203_ = lean_ctor_get(v_l_1177_, 2);
v_lhs_1204_ = lean_ctor_get(v_r_1178_, 1);
v_op_1205_ = lean_ctor_get_uint8(v_r_1178_, sizeof(void*)*3 + 8);
v_rhs_1206_ = lean_ctor_get(v_r_1178_, 2);
v___x_1207_ = lean_box(v_op_1202_);
v___x_1208_ = lean_obj_tag_nat(v___x_1207_);
lean_dec(v___x_1207_);
v___x_1209_ = lean_box(v_op_1205_);
v___x_1210_ = lean_obj_tag_nat(v___x_1209_);
lean_dec(v___x_1209_);
v___x_1211_ = lean_nat_dec_eq(v___x_1208_, v___x_1210_);
if (v___x_1211_ == 0)
{
return v___x_1211_;
}
else
{
uint8_t v_decide_1212_; 
v_decide_1212_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_lhs_1201_, v_lhs_1204_);
if (v_decide_1212_ == 0)
{
return v___x_1181_;
}
else
{
uint8_t v_decide_1213_; 
v_decide_1213_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_rhs_1203_, v_rhs_1206_);
if (v_decide_1213_ == 0)
{
return v___x_1181_;
}
else
{
return v___x_1211_;
}
}
}
}
else
{
return v___x_1181_;
}
}
case 4:
{
if (lean_ptr_tag(v_r_1178_) == 4)
{
lean_object* v_op_1214_; lean_object* v_operand_1215_; lean_object* v_op_1216_; lean_object* v_operand_1217_; uint8_t v___x_1218_; 
v_op_1214_ = lean_ctor_get(v_l_1177_, 1);
v_operand_1215_ = lean_ctor_get(v_l_1177_, 2);
v_op_1216_ = lean_ctor_get(v_r_1178_, 1);
v_operand_1217_ = lean_ctor_get(v_r_1178_, 2);
v___x_1218_ = l_Std_Tactic_BVDecide_instDecidableEqBVUnOp_decEq(v_op_1214_, v_op_1216_);
if (v___x_1218_ == 0)
{
return v___x_1218_;
}
else
{
uint8_t v_decide_1219_; 
v_decide_1219_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_operand_1215_, v_operand_1217_);
if (v_decide_1219_ == 0)
{
return v___x_1181_;
}
else
{
return v___x_1218_;
}
}
}
else
{
return v___x_1181_;
}
}
case 5:
{
if (lean_ptr_tag(v_r_1178_) == 5)
{
lean_object* v_l_1220_; lean_object* v_r_1221_; lean_object* v_lhs_1222_; lean_object* v_rhs_1223_; lean_object* v_l_1224_; lean_object* v_r_1225_; lean_object* v_lhs_1226_; lean_object* v_rhs_1227_; uint8_t v___x_1228_; 
v_l_1220_ = lean_ctor_get(v_l_1177_, 0);
v_r_1221_ = lean_ctor_get(v_l_1177_, 1);
v_lhs_1222_ = lean_ctor_get(v_l_1177_, 3);
v_rhs_1223_ = lean_ctor_get(v_l_1177_, 4);
v_l_1224_ = lean_ctor_get(v_r_1178_, 0);
v_r_1225_ = lean_ctor_get(v_r_1178_, 1);
v_lhs_1226_ = lean_ctor_get(v_r_1178_, 3);
v_rhs_1227_ = lean_ctor_get(v_r_1178_, 4);
v___x_1228_ = lean_nat_dec_eq(v_l_1220_, v_l_1224_);
if (v___x_1228_ == 0)
{
return v___x_1181_;
}
else
{
uint8_t v___x_1229_; 
v___x_1229_ = lean_nat_dec_eq(v_r_1221_, v_r_1225_);
if (v___x_1229_ == 0)
{
return v___x_1229_;
}
else
{
uint8_t v_decide_1230_; 
v_decide_1230_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_lhs_1222_, v_lhs_1226_);
if (v_decide_1230_ == 0)
{
return v___x_1181_;
}
else
{
uint8_t v_decide_1231_; 
v_decide_1231_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_rhs_1223_, v_rhs_1227_);
if (v_decide_1231_ == 0)
{
return v___x_1181_;
}
else
{
return v___x_1229_;
}
}
}
}
}
else
{
return v___x_1181_;
}
}
case 6:
{
if (lean_ptr_tag(v_r_1178_) == 6)
{
lean_object* v_w_1232_; lean_object* v_n_1233_; lean_object* v_expr_1234_; lean_object* v_w_1235_; lean_object* v_n_1236_; lean_object* v_expr_1237_; uint8_t v___x_1238_; 
v_w_1232_ = lean_ctor_get(v_l_1177_, 0);
v_n_1233_ = lean_ctor_get(v_l_1177_, 2);
v_expr_1234_ = lean_ctor_get(v_l_1177_, 3);
v_w_1235_ = lean_ctor_get(v_r_1178_, 0);
v_n_1236_ = lean_ctor_get(v_r_1178_, 2);
v_expr_1237_ = lean_ctor_get(v_r_1178_, 3);
v___x_1238_ = lean_nat_dec_eq(v_n_1233_, v_n_1236_);
if (v___x_1238_ == 0)
{
return v___x_1181_;
}
else
{
uint8_t v___x_1239_; 
v___x_1239_ = lean_nat_dec_eq(v_w_1232_, v_w_1235_);
if (v___x_1239_ == 0)
{
return v___x_1239_;
}
else
{
uint8_t v_decide_1240_; 
v_decide_1240_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_expr_1234_, v_expr_1237_);
if (v_decide_1240_ == 0)
{
return v___x_1181_;
}
else
{
return v___x_1239_;
}
}
}
}
else
{
return v___x_1181_;
}
}
case 7:
{
if (lean_ptr_tag(v_r_1178_) == 7)
{
lean_object* v_n_1241_; lean_object* v_lhs_1242_; lean_object* v_rhs_1243_; lean_object* v_n_1244_; lean_object* v_lhs_1245_; lean_object* v_rhs_1246_; uint8_t v___x_1247_; 
v_n_1241_ = lean_ctor_get(v_l_1177_, 1);
v_lhs_1242_ = lean_ctor_get(v_l_1177_, 2);
v_rhs_1243_ = lean_ctor_get(v_l_1177_, 3);
v_n_1244_ = lean_ctor_get(v_r_1178_, 1);
v_lhs_1245_ = lean_ctor_get(v_r_1178_, 2);
v_rhs_1246_ = lean_ctor_get(v_r_1178_, 3);
v___x_1247_ = lean_nat_dec_eq(v_n_1241_, v_n_1244_);
if (v___x_1247_ == 0)
{
return v___x_1247_;
}
else
{
uint8_t v_decide_1248_; 
v_decide_1248_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_lhs_1242_, v_lhs_1245_);
if (v_decide_1248_ == 0)
{
return v___x_1181_;
}
else
{
uint8_t v_decide_1249_; 
v_decide_1249_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_rhs_1243_, v_rhs_1246_);
if (v_decide_1249_ == 0)
{
return v___x_1181_;
}
else
{
return v___x_1247_;
}
}
}
}
else
{
return v___x_1181_;
}
}
case 8:
{
if (lean_ptr_tag(v_r_1178_) == 8)
{
lean_object* v_n_1250_; lean_object* v_lhs_1251_; lean_object* v_rhs_1252_; lean_object* v_n_1253_; lean_object* v_lhs_1254_; lean_object* v_rhs_1255_; uint8_t v___x_1256_; 
v_n_1250_ = lean_ctor_get(v_l_1177_, 1);
v_lhs_1251_ = lean_ctor_get(v_l_1177_, 2);
v_rhs_1252_ = lean_ctor_get(v_l_1177_, 3);
v_n_1253_ = lean_ctor_get(v_r_1178_, 1);
v_lhs_1254_ = lean_ctor_get(v_r_1178_, 2);
v_rhs_1255_ = lean_ctor_get(v_r_1178_, 3);
v___x_1256_ = lean_nat_dec_eq(v_n_1250_, v_n_1253_);
if (v___x_1256_ == 0)
{
return v___x_1256_;
}
else
{
uint8_t v_decide_1257_; 
v_decide_1257_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_lhs_1251_, v_lhs_1254_);
if (v_decide_1257_ == 0)
{
return v___x_1181_;
}
else
{
uint8_t v_decide_1258_; 
v_decide_1258_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_rhs_1252_, v_rhs_1255_);
if (v_decide_1258_ == 0)
{
return v___x_1181_;
}
else
{
return v___x_1256_;
}
}
}
}
else
{
return v___x_1181_;
}
}
case 9:
{
if (lean_ptr_tag(v_r_1178_) == 9)
{
lean_object* v_n_1259_; lean_object* v_lhs_1260_; lean_object* v_rhs_1261_; lean_object* v_n_1262_; lean_object* v_lhs_1263_; lean_object* v_rhs_1264_; uint8_t v___x_1265_; 
v_n_1259_ = lean_ctor_get(v_l_1177_, 1);
v_lhs_1260_ = lean_ctor_get(v_l_1177_, 2);
v_rhs_1261_ = lean_ctor_get(v_l_1177_, 3);
v_n_1262_ = lean_ctor_get(v_r_1178_, 1);
v_lhs_1263_ = lean_ctor_get(v_r_1178_, 2);
v_rhs_1264_ = lean_ctor_get(v_r_1178_, 3);
v___x_1265_ = lean_nat_dec_eq(v_n_1259_, v_n_1262_);
if (v___x_1265_ == 0)
{
return v___x_1265_;
}
else
{
uint8_t v_decide_1266_; 
v_decide_1266_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_lhs_1260_, v_lhs_1263_);
if (v_decide_1266_ == 0)
{
return v___x_1181_;
}
else
{
uint8_t v_decide_1267_; 
v_decide_1267_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_rhs_1261_, v_rhs_1264_);
if (v_decide_1267_ == 0)
{
return v___x_1181_;
}
else
{
return v___x_1265_;
}
}
}
}
else
{
return v___x_1181_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
v___jp_1268_:
{
switch(lean_ptr_tag(v_r_1178_))
{
case 0:
{
uint64_t v_hashCode_1270_; 
v_hashCode_1270_ = lean_ctor_get_uint64(v_r_1178_, sizeof(void*)*2);
v___y_1183_ = v___y_1269_;
v___y_1184_ = v_hashCode_1270_;
goto v___jp_1182_;
}
case 1:
{
uint64_t v_hashCode_1271_; 
v_hashCode_1271_ = lean_ctor_get_uint64(v_r_1178_, sizeof(void*)*2);
v___y_1183_ = v___y_1269_;
v___y_1184_ = v_hashCode_1271_;
goto v___jp_1182_;
}
case 3:
{
uint64_t v_hashCode_1272_; 
v_hashCode_1272_ = lean_ctor_get_uint64(v_r_1178_, sizeof(void*)*3);
v___y_1183_ = v___y_1269_;
v___y_1184_ = v_hashCode_1272_;
goto v___jp_1182_;
}
case 4:
{
uint64_t v_hashCode_1273_; 
v_hashCode_1273_ = lean_ctor_get_uint64(v_r_1178_, sizeof(void*)*3);
v___y_1183_ = v___y_1269_;
v___y_1184_ = v_hashCode_1273_;
goto v___jp_1182_;
}
case 5:
{
uint64_t v_hashCode_1274_; 
v_hashCode_1274_ = lean_ctor_get_uint64(v_r_1178_, sizeof(void*)*5);
v___y_1183_ = v___y_1269_;
v___y_1184_ = v_hashCode_1274_;
goto v___jp_1182_;
}
default: 
{
uint64_t v_hashCode_1275_; 
v_hashCode_1275_ = lean_ctor_get_uint64(v_r_1178_, sizeof(void*)*4);
v___y_1183_ = v___y_1269_;
v___y_1184_ = v_hashCode_1275_;
goto v___jp_1182_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_decEq___redArg___boxed(lean_object* v_l_1282_, lean_object* v_r_1283_){
_start:
{
uint8_t v_res_1284_; lean_object* v_r_1285_; 
v_res_1284_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_l_1282_, v_r_1283_);
lean_dec_ref(v_r_1283_);
lean_dec_ref(v_l_1282_);
v_r_1285_ = lean_box(v_res_1284_);
return v_r_1285_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVExpr_decEq(lean_object* v_w_1286_, lean_object* v_l_1287_, lean_object* v_r_1288_){
_start:
{
uint8_t v___x_1289_; 
v___x_1289_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_l_1287_, v_r_1288_);
return v___x_1289_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_decEq___boxed(lean_object* v_w_1290_, lean_object* v_l_1291_, lean_object* v_r_1292_){
_start:
{
uint8_t v_res_1293_; lean_object* v_r_1294_; 
v_res_1293_ = l_Std_Tactic_BVDecide_BVExpr_decEq(v_w_1290_, v_l_1291_, v_r_1292_);
lean_dec_ref(v_r_1292_);
lean_dec_ref(v_l_1291_);
lean_dec(v_w_1290_);
v_r_1294_ = lean_box(v_res_1293_);
return v_r_1294_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_toString(lean_object* v_w_1304_, lean_object* v_x_1305_){
_start:
{
switch(lean_ptr_tag(v_x_1305_))
{
case 0:
{
lean_object* v_idx_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v_idx_1306_ = lean_ctor_get(v_x_1305_, 1);
lean_inc(v_idx_1306_);
lean_dec_ref_known(v_x_1305_, 2);
v___x_1307_ = ((lean_object*)(l_Std_Tactic_BVDecide_instReprBVBit_repr___redArg___closed__1));
v___x_1308_ = l_Nat_reprFast(v_idx_1306_);
lean_dec(v_idx_1306_);
v___x_1309_ = lean_string_append(v___x_1307_, v___x_1308_);
lean_dec_ref(v___x_1308_);
return v___x_1309_;
}
case 1:
{
lean_object* v_val_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; 
v_val_1310_ = lean_ctor_get(v_x_1305_, 1);
lean_inc(v_val_1310_);
lean_dec_ref_known(v_x_1305_, 2);
v___x_1311_ = l_BitVec_repr(v_w_1304_, v_val_1310_);
v___x_1312_ = l_Std_Format_defWidth;
v___x_1313_ = lean_unsigned_to_nat(0u);
v___x_1314_ = l_Std_Format_pretty(v___x_1311_, v___x_1312_, v___x_1313_, v___x_1313_);
return v___x_1314_;
}
case 2:
{
lean_object* v_w_1315_; lean_object* v_start_1316_; lean_object* v_expr_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; 
v_w_1315_ = lean_ctor_get(v_x_1305_, 0);
lean_inc(v_w_1315_);
v_start_1316_ = lean_ctor_get(v_x_1305_, 1);
lean_inc(v_start_1316_);
v_expr_1317_ = lean_ctor_get(v_x_1305_, 3);
lean_inc_ref(v_expr_1317_);
lean_dec_ref_known(v_x_1305_, 4);
v___x_1318_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1315_, v_expr_1317_);
lean_dec(v_w_1315_);
v___x_1319_ = ((lean_object*)(l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__1));
v___x_1320_ = lean_string_append(v___x_1318_, v___x_1319_);
v___x_1321_ = l_Nat_reprFast(v_start_1316_);
lean_dec(v_start_1316_);
v___x_1322_ = lean_string_append(v___x_1320_, v___x_1321_);
lean_dec_ref(v___x_1321_);
v___x_1323_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__0));
v___x_1324_ = lean_string_append(v___x_1322_, v___x_1323_);
v___x_1325_ = l_Nat_reprFast(v_w_1304_);
v___x_1326_ = lean_string_append(v___x_1324_, v___x_1325_);
lean_dec_ref(v___x_1325_);
v___x_1327_ = ((lean_object*)(l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__2));
v___x_1328_ = lean_string_append(v___x_1326_, v___x_1327_);
return v___x_1328_;
}
case 3:
{
lean_object* v_lhs_1329_; uint8_t v_op_1330_; lean_object* v_rhs_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; 
v_lhs_1329_ = lean_ctor_get(v_x_1305_, 1);
lean_inc_ref(v_lhs_1329_);
v_op_1330_ = lean_ctor_get_uint8(v_x_1305_, sizeof(void*)*3 + 8);
v_rhs_1331_ = lean_ctor_get(v_x_1305_, 2);
lean_inc_ref(v_rhs_1331_);
lean_dec_ref_known(v_x_1305_, 3);
v___x_1332_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_1333_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1304_, v_lhs_1329_);
v___x_1334_ = lean_string_append(v___x_1332_, v___x_1333_);
lean_dec_ref(v___x_1333_);
v___x_1335_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__2));
v___x_1336_ = lean_string_append(v___x_1334_, v___x_1335_);
v___x_1337_ = l_Std_Tactic_BVDecide_BVBinOp_toString(v_op_1330_);
v___x_1338_ = lean_string_append(v___x_1336_, v___x_1337_);
lean_dec_ref(v___x_1337_);
v___x_1339_ = lean_string_append(v___x_1338_, v___x_1335_);
v___x_1340_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1304_, v_rhs_1331_);
v___x_1341_ = lean_string_append(v___x_1339_, v___x_1340_);
lean_dec_ref(v___x_1340_);
v___x_1342_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1343_ = lean_string_append(v___x_1341_, v___x_1342_);
return v___x_1343_;
}
case 4:
{
lean_object* v_op_1344_; lean_object* v_operand_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v_op_1344_ = lean_ctor_get(v_x_1305_, 1);
lean_inc(v_op_1344_);
v_operand_1345_ = lean_ctor_get(v_x_1305_, 2);
lean_inc_ref(v_operand_1345_);
lean_dec_ref_known(v_x_1305_, 3);
v___x_1346_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_1347_ = l_Std_Tactic_BVDecide_BVUnOp_toString(v_op_1344_);
lean_dec(v_op_1344_);
v___x_1348_ = lean_string_append(v___x_1346_, v___x_1347_);
lean_dec_ref(v___x_1347_);
v___x_1349_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__2));
v___x_1350_ = lean_string_append(v___x_1348_, v___x_1349_);
v___x_1351_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1304_, v_operand_1345_);
v___x_1352_ = lean_string_append(v___x_1350_, v___x_1351_);
lean_dec_ref(v___x_1351_);
v___x_1353_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1354_ = lean_string_append(v___x_1352_, v___x_1353_);
return v___x_1354_;
}
case 5:
{
lean_object* v_l_1355_; lean_object* v_r_1356_; lean_object* v_lhs_1357_; lean_object* v_rhs_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; 
v_l_1355_ = lean_ctor_get(v_x_1305_, 0);
lean_inc(v_l_1355_);
v_r_1356_ = lean_ctor_get(v_x_1305_, 1);
lean_inc(v_r_1356_);
v_lhs_1357_ = lean_ctor_get(v_x_1305_, 3);
lean_inc_ref(v_lhs_1357_);
v_rhs_1358_ = lean_ctor_get(v_x_1305_, 4);
lean_inc_ref(v_rhs_1358_);
lean_dec_ref_known(v_x_1305_, 5);
v___x_1359_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_1360_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_l_1355_, v_lhs_1357_);
lean_dec(v_l_1355_);
v___x_1361_ = lean_string_append(v___x_1359_, v___x_1360_);
lean_dec_ref(v___x_1360_);
v___x_1362_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__4));
v___x_1363_ = lean_string_append(v___x_1361_, v___x_1362_);
v___x_1364_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_r_1356_, v_rhs_1358_);
lean_dec(v_r_1356_);
v___x_1365_ = lean_string_append(v___x_1363_, v___x_1364_);
lean_dec_ref(v___x_1364_);
v___x_1366_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1367_ = lean_string_append(v___x_1365_, v___x_1366_);
return v___x_1367_;
}
case 6:
{
lean_object* v_w_1368_; lean_object* v_n_1369_; lean_object* v_expr_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; 
v_w_1368_ = lean_ctor_get(v_x_1305_, 0);
lean_inc(v_w_1368_);
v_n_1369_ = lean_ctor_get(v_x_1305_, 2);
lean_inc(v_n_1369_);
v_expr_1370_ = lean_ctor_get(v_x_1305_, 3);
lean_inc_ref(v_expr_1370_);
lean_dec_ref_known(v_x_1305_, 4);
v___x_1371_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__5));
v___x_1372_ = l_Nat_reprFast(v_n_1369_);
lean_dec(v_n_1369_);
v___x_1373_ = lean_string_append(v___x_1371_, v___x_1372_);
lean_dec_ref(v___x_1372_);
v___x_1374_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__2));
v___x_1375_ = lean_string_append(v___x_1373_, v___x_1374_);
v___x_1376_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1368_, v_expr_1370_);
lean_dec(v_w_1368_);
v___x_1377_ = lean_string_append(v___x_1375_, v___x_1376_);
lean_dec_ref(v___x_1376_);
v___x_1378_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1379_ = lean_string_append(v___x_1377_, v___x_1378_);
return v___x_1379_;
}
case 7:
{
lean_object* v_n_1380_; lean_object* v_lhs_1381_; lean_object* v_rhs_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; 
v_n_1380_ = lean_ctor_get(v_x_1305_, 1);
lean_inc(v_n_1380_);
v_lhs_1381_ = lean_ctor_get(v_x_1305_, 2);
lean_inc_ref(v_lhs_1381_);
v_rhs_1382_ = lean_ctor_get(v_x_1305_, 3);
lean_inc_ref(v_rhs_1382_);
lean_dec_ref_known(v_x_1305_, 4);
v___x_1383_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_1384_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1304_, v_lhs_1381_);
v___x_1385_ = lean_string_append(v___x_1383_, v___x_1384_);
lean_dec_ref(v___x_1384_);
v___x_1386_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__6));
v___x_1387_ = lean_string_append(v___x_1385_, v___x_1386_);
v___x_1388_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_n_1380_, v_rhs_1382_);
lean_dec(v_n_1380_);
v___x_1389_ = lean_string_append(v___x_1387_, v___x_1388_);
lean_dec_ref(v___x_1388_);
v___x_1390_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1391_ = lean_string_append(v___x_1389_, v___x_1390_);
return v___x_1391_;
}
case 8:
{
lean_object* v_n_1392_; lean_object* v_lhs_1393_; lean_object* v_rhs_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; 
v_n_1392_ = lean_ctor_get(v_x_1305_, 1);
lean_inc(v_n_1392_);
v_lhs_1393_ = lean_ctor_get(v_x_1305_, 2);
lean_inc_ref(v_lhs_1393_);
v_rhs_1394_ = lean_ctor_get(v_x_1305_, 3);
lean_inc_ref(v_rhs_1394_);
lean_dec_ref_known(v_x_1305_, 4);
v___x_1395_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_1396_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1304_, v_lhs_1393_);
v___x_1397_ = lean_string_append(v___x_1395_, v___x_1396_);
lean_dec_ref(v___x_1396_);
v___x_1398_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__7));
v___x_1399_ = lean_string_append(v___x_1397_, v___x_1398_);
v___x_1400_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_n_1392_, v_rhs_1394_);
lean_dec(v_n_1392_);
v___x_1401_ = lean_string_append(v___x_1399_, v___x_1400_);
lean_dec_ref(v___x_1400_);
v___x_1402_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1403_ = lean_string_append(v___x_1401_, v___x_1402_);
return v___x_1403_;
}
case 9:
{
lean_object* v_n_1404_; lean_object* v_lhs_1405_; lean_object* v_rhs_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; 
v_n_1404_ = lean_ctor_get(v_x_1305_, 1);
lean_inc(v_n_1404_);
v_lhs_1405_ = lean_ctor_get(v_x_1305_, 2);
lean_inc_ref(v_lhs_1405_);
v_rhs_1406_ = lean_ctor_get(v_x_1305_, 3);
lean_inc_ref(v_rhs_1406_);
lean_dec_ref_known(v_x_1305_, 4);
v___x_1407_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_1408_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1304_, v_lhs_1405_);
v___x_1409_ = lean_string_append(v___x_1407_, v___x_1408_);
lean_dec_ref(v___x_1408_);
v___x_1410_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__8));
v___x_1411_ = lean_string_append(v___x_1409_, v___x_1410_);
v___x_1412_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_n_1404_, v_rhs_1406_);
lean_dec(v_n_1404_);
v___x_1413_ = lean_string_append(v___x_1411_, v___x_1412_);
lean_dec_ref(v___x_1412_);
v___x_1414_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1415_ = lean_string_append(v___x_1413_, v___x_1414_);
return v___x_1415_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_toString___boxed(lean_object* v_w_1416_, lean_object* v_x_1417_){
_start:
{
lean_object* v_res_1418_; 
v_res_1418_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1416_, v_x_1417_);
lean_dec(v_w_1416_);
return v_res_1418_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instToString(lean_object* v_w_1419_){
_start:
{
lean_object* v___x_1420_; 
v___x_1420_ = lean_alloc_closure((void*)(l_Std_Tactic_BVDecide_BVExpr_toString___boxed), 2, 1);
lean_closure_set(v___x_1420_, 0, v_w_1419_);
return v___x_1420_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec_hash(lean_object* v_t_1425_){
_start:
{
lean_object* v_w_1426_; lean_object* v_bv_1427_; uint64_t v___x_1428_; uint64_t v___x_1429_; uint64_t v___x_1430_; 
v_w_1426_ = lean_ctor_get(v_t_1425_, 0);
v_bv_1427_ = lean_ctor_get(v_t_1425_, 1);
v___x_1428_ = lean_uint64_of_nat(v_w_1426_);
v___x_1429_ = l_BitVec_hash(v_w_1426_, v_bv_1427_);
v___x_1430_ = lean_uint64_mix_hash(v___x_1428_, v___x_1429_);
return v___x_1430_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec_hash___boxed(lean_object* v_t_1431_){
_start:
{
uint64_t v_res_1432_; lean_object* v_r_1433_; 
v_res_1432_ = l_Std_Tactic_BVDecide_BVExpr_instHashablePackedBitVec_hash(v_t_1431_);
lean_dec_ref(v_t_1431_);
v_r_1433_ = lean_box_uint64(v_res_1432_);
return v_r_1433_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec_decEq(lean_object* v_x_1436_, lean_object* v_x_1437_){
_start:
{
lean_object* v_w_1438_; lean_object* v_bv_1439_; lean_object* v_w_1440_; lean_object* v_bv_1441_; uint8_t v___x_1442_; 
v_w_1438_ = lean_ctor_get(v_x_1436_, 0);
v_bv_1439_ = lean_ctor_get(v_x_1436_, 1);
v_w_1440_ = lean_ctor_get(v_x_1437_, 0);
v_bv_1441_ = lean_ctor_get(v_x_1437_, 1);
v___x_1442_ = lean_nat_dec_eq(v_w_1438_, v_w_1440_);
if (v___x_1442_ == 0)
{
return v___x_1442_;
}
else
{
uint8_t v___x_1443_; 
v___x_1443_ = lean_nat_dec_eq(v_bv_1439_, v_bv_1441_);
return v___x_1443_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec_decEq___boxed(lean_object* v_x_1444_, lean_object* v_x_1445_){
_start:
{
uint8_t v_res_1446_; lean_object* v_r_1447_; 
v_res_1446_ = l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec_decEq(v_x_1444_, v_x_1445_);
lean_dec_ref(v_x_1445_);
lean_dec_ref(v_x_1444_);
v_r_1447_ = lean_box(v_res_1446_);
return v_r_1447_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec(lean_object* v_x_1448_, lean_object* v_x_1449_){
_start:
{
uint8_t v___x_1450_; 
v___x_1450_ = l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec_decEq(v_x_1448_, v_x_1449_);
return v___x_1450_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec___boxed(lean_object* v_x_1451_, lean_object* v_x_1452_){
_start:
{
uint8_t v_res_1453_; lean_object* v_r_1454_; 
v_res_1453_ = l_Std_Tactic_BVDecide_BVExpr_instDecidableEqPackedBitVec(v_x_1451_, v_x_1452_);
lean_dec_ref(v_x_1452_);
lean_dec_ref(v_x_1451_);
v_r_1454_ = lean_box(v_res_1453_);
return v_r_1454_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_Assignment_get(lean_object* v_assign_1455_, lean_object* v_idx_1456_){
_start:
{
lean_object* v___x_1457_; 
v___x_1457_ = l_Lean_RArray_getImpl___redArg(v_assign_1455_, v_idx_1456_);
return v___x_1457_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_Assignment_get___boxed(lean_object* v_assign_1458_, lean_object* v_idx_1459_){
_start:
{
lean_object* v_res_1460_; 
v_res_1460_ = l_Std_Tactic_BVDecide_BVExpr_Assignment_get(v_assign_1458_, v_idx_1459_);
lean_dec(v_idx_1459_);
lean_dec_ref(v_assign_1458_);
return v_res_1460_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_eval(lean_object* v_w_1461_, lean_object* v_assign_1462_, lean_object* v_x_1463_){
_start:
{
switch(lean_ptr_tag(v_x_1463_))
{
case 0:
{
lean_object* v_idx_1464_; lean_object* v_packedBv_1465_; lean_object* v_w_1466_; lean_object* v_bv_1467_; uint8_t v___x_1468_; 
v_idx_1464_ = lean_ctor_get(v_x_1463_, 1);
lean_inc(v_idx_1464_);
lean_dec_ref_known(v_x_1463_, 2);
v_packedBv_1465_ = l_Lean_RArray_getImpl___redArg(v_assign_1462_, v_idx_1464_);
lean_dec(v_idx_1464_);
v_w_1466_ = lean_ctor_get(v_packedBv_1465_, 0);
lean_inc(v_w_1466_);
v_bv_1467_ = lean_ctor_get(v_packedBv_1465_, 1);
lean_inc(v_bv_1467_);
lean_dec(v_packedBv_1465_);
v___x_1468_ = lean_nat_dec_eq(v_w_1466_, v_w_1461_);
if (v___x_1468_ == 0)
{
lean_object* v___x_1469_; 
v___x_1469_ = l_BitVec_setWidth(v_w_1466_, v_w_1461_, v_bv_1467_);
lean_dec(v_bv_1467_);
lean_dec(v_w_1461_);
lean_dec(v_w_1466_);
return v___x_1469_;
}
else
{
lean_dec(v_w_1466_);
lean_dec(v_w_1461_);
return v_bv_1467_;
}
}
case 1:
{
lean_object* v_val_1470_; 
lean_dec(v_w_1461_);
v_val_1470_ = lean_ctor_get(v_x_1463_, 1);
lean_inc(v_val_1470_);
lean_dec_ref_known(v_x_1463_, 2);
return v_val_1470_;
}
case 2:
{
lean_object* v_w_1471_; lean_object* v_start_1472_; lean_object* v_expr_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; 
v_w_1471_ = lean_ctor_get(v_x_1463_, 0);
lean_inc(v_w_1471_);
v_start_1472_ = lean_ctor_get(v_x_1463_, 1);
lean_inc(v_start_1472_);
v_expr_1473_ = lean_ctor_get(v_x_1463_, 3);
lean_inc_ref(v_expr_1473_);
lean_dec_ref_known(v_x_1463_, 4);
v___x_1474_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1471_, v_assign_1462_, v_expr_1473_);
v___x_1475_ = l_BitVec_extractLsb_x27___redArg(v_start_1472_, v_w_1461_, v___x_1474_);
lean_dec(v___x_1474_);
lean_dec(v_w_1461_);
lean_dec(v_start_1472_);
return v___x_1475_;
}
case 3:
{
lean_object* v_lhs_1476_; uint8_t v_op_1477_; lean_object* v_rhs_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; 
v_lhs_1476_ = lean_ctor_get(v_x_1463_, 1);
lean_inc_ref(v_lhs_1476_);
v_op_1477_ = lean_ctor_get_uint8(v_x_1463_, sizeof(void*)*3 + 8);
v_rhs_1478_ = lean_ctor_get(v_x_1463_, 2);
lean_inc_ref(v_rhs_1478_);
lean_dec_ref_known(v_x_1463_, 3);
lean_inc_n(v_w_1461_, 2);
v___x_1479_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1461_, v_assign_1462_, v_lhs_1476_);
v___x_1480_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1461_, v_assign_1462_, v_rhs_1478_);
v___x_1481_ = l_Std_Tactic_BVDecide_BVBinOp_eval(v_w_1461_, v_op_1477_, v___x_1479_, v___x_1480_);
lean_dec(v___x_1480_);
lean_dec(v___x_1479_);
lean_dec(v_w_1461_);
return v___x_1481_;
}
case 4:
{
lean_object* v_op_1482_; lean_object* v_operand_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; 
v_op_1482_ = lean_ctor_get(v_x_1463_, 1);
lean_inc(v_op_1482_);
v_operand_1483_ = lean_ctor_get(v_x_1463_, 2);
lean_inc_ref(v_operand_1483_);
lean_dec_ref_known(v_x_1463_, 3);
lean_inc(v_w_1461_);
v___x_1484_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1461_, v_assign_1462_, v_operand_1483_);
v___x_1485_ = l_Std_Tactic_BVDecide_BVUnOp_eval(v_w_1461_, v_op_1482_, v___x_1484_);
lean_dec(v_op_1482_);
return v___x_1485_;
}
case 5:
{
lean_object* v_l_1486_; lean_object* v_r_1487_; lean_object* v_lhs_1488_; lean_object* v_rhs_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; 
lean_dec(v_w_1461_);
v_l_1486_ = lean_ctor_get(v_x_1463_, 0);
lean_inc(v_l_1486_);
v_r_1487_ = lean_ctor_get(v_x_1463_, 1);
lean_inc_n(v_r_1487_, 2);
v_lhs_1488_ = lean_ctor_get(v_x_1463_, 3);
lean_inc_ref(v_lhs_1488_);
v_rhs_1489_ = lean_ctor_get(v_x_1463_, 4);
lean_inc_ref(v_rhs_1489_);
lean_dec_ref_known(v_x_1463_, 5);
v___x_1490_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_l_1486_, v_assign_1462_, v_lhs_1488_);
v___x_1491_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_r_1487_, v_assign_1462_, v_rhs_1489_);
v___x_1492_ = l_BitVec_append___redArg(v_r_1487_, v___x_1490_, v___x_1491_);
lean_dec(v___x_1491_);
lean_dec(v___x_1490_);
lean_dec(v_r_1487_);
return v___x_1492_;
}
case 6:
{
lean_object* v_w_1493_; lean_object* v_n_1494_; lean_object* v_expr_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; 
lean_dec(v_w_1461_);
v_w_1493_ = lean_ctor_get(v_x_1463_, 0);
lean_inc_n(v_w_1493_, 2);
v_n_1494_ = lean_ctor_get(v_x_1463_, 2);
lean_inc(v_n_1494_);
v_expr_1495_ = lean_ctor_get(v_x_1463_, 3);
lean_inc_ref(v_expr_1495_);
lean_dec_ref_known(v_x_1463_, 4);
v___x_1496_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1493_, v_assign_1462_, v_expr_1495_);
v___x_1497_ = l_BitVec_replicate(v_w_1493_, v_n_1494_, v___x_1496_);
lean_dec(v___x_1496_);
lean_dec(v_n_1494_);
lean_dec(v_w_1493_);
return v___x_1497_;
}
case 7:
{
lean_object* v_n_1498_; lean_object* v_lhs_1499_; lean_object* v_rhs_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; 
v_n_1498_ = lean_ctor_get(v_x_1463_, 1);
lean_inc(v_n_1498_);
v_lhs_1499_ = lean_ctor_get(v_x_1463_, 2);
lean_inc_ref(v_lhs_1499_);
v_rhs_1500_ = lean_ctor_get(v_x_1463_, 3);
lean_inc_ref(v_rhs_1500_);
lean_dec_ref_known(v_x_1463_, 4);
lean_inc(v_w_1461_);
v___x_1501_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1461_, v_assign_1462_, v_lhs_1499_);
v___x_1502_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_n_1498_, v_assign_1462_, v_rhs_1500_);
v___x_1503_ = l_BitVec_shiftLeft(v_w_1461_, v___x_1501_, v___x_1502_);
lean_dec(v___x_1502_);
lean_dec(v___x_1501_);
lean_dec(v_w_1461_);
return v___x_1503_;
}
case 8:
{
lean_object* v_n_1504_; lean_object* v_lhs_1505_; lean_object* v_rhs_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; 
v_n_1504_ = lean_ctor_get(v_x_1463_, 1);
lean_inc(v_n_1504_);
v_lhs_1505_ = lean_ctor_get(v_x_1463_, 2);
lean_inc_ref(v_lhs_1505_);
v_rhs_1506_ = lean_ctor_get(v_x_1463_, 3);
lean_inc_ref(v_rhs_1506_);
lean_dec_ref_known(v_x_1463_, 4);
v___x_1507_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1461_, v_assign_1462_, v_lhs_1505_);
v___x_1508_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_n_1504_, v_assign_1462_, v_rhs_1506_);
v___x_1509_ = lean_nat_shiftr(v___x_1507_, v___x_1508_);
lean_dec(v___x_1508_);
lean_dec(v___x_1507_);
return v___x_1509_;
}
case 9:
{
lean_object* v_n_1510_; lean_object* v_lhs_1511_; lean_object* v_rhs_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; 
v_n_1510_ = lean_ctor_get(v_x_1463_, 1);
lean_inc(v_n_1510_);
v_lhs_1511_ = lean_ctor_get(v_x_1463_, 2);
lean_inc_ref(v_lhs_1511_);
v_rhs_1512_ = lean_ctor_get(v_x_1463_, 3);
lean_inc_ref(v_rhs_1512_);
lean_dec_ref_known(v_x_1463_, 4);
lean_inc(v_w_1461_);
v___x_1513_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1461_, v_assign_1462_, v_lhs_1511_);
v___x_1514_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_n_1510_, v_assign_1462_, v_rhs_1512_);
v___x_1515_ = l_BitVec_sshiftRight(v_w_1461_, v___x_1513_, v___x_1514_);
lean_dec(v___x_1514_);
lean_dec(v_w_1461_);
return v___x_1515_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVExpr_eval___boxed(lean_object* v_w_1516_, lean_object* v_assign_1517_, lean_object* v_x_1518_){
_start:
{
lean_object* v_res_1519_; 
v_res_1519_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1516_, v_assign_1517_, v_x_1518_);
lean_dec_ref(v_assign_1517_);
return v_res_1519_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorIdx___impl(uint8_t v_x_1520_){
_start:
{
lean_object* v___x_1521_; lean_object* v___x_1522_; 
v___x_1521_ = lean_box(v_x_1520_);
v___x_1522_ = lean_obj_tag_nat(v___x_1521_);
lean_dec(v___x_1521_);
return v___x_1522_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorIdx___impl___boxed(lean_object* v_x_1523_){
_start:
{
uint8_t v_x_4__boxed_1524_; lean_object* v_res_1525_; 
v_x_4__boxed_1524_ = lean_unbox(v_x_1523_);
v_res_1525_ = l_Std_Tactic_BVDecide_BVBinPred_ctorIdx___impl(v_x_4__boxed_1524_);
return v_res_1525_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorElim___redArg(lean_object* v_k_1526_){
_start:
{
lean_inc(v_k_1526_);
return v_k_1526_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorElim___redArg___boxed(lean_object* v_k_1527_){
_start:
{
lean_object* v_res_1528_; 
v_res_1528_ = l_Std_Tactic_BVDecide_BVBinPred_ctorElim___redArg(v_k_1527_);
lean_dec(v_k_1527_);
return v_res_1528_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorElim(lean_object* v_motive_1529_, lean_object* v_ctorIdx_1530_, uint8_t v_t_1531_, lean_object* v_h_1532_, lean_object* v_k_1533_){
_start:
{
lean_inc(v_k_1533_);
return v_k_1533_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ctorElim___boxed(lean_object* v_motive_1534_, lean_object* v_ctorIdx_1535_, lean_object* v_t_1536_, lean_object* v_h_1537_, lean_object* v_k_1538_){
_start:
{
uint8_t v_t_boxed_1539_; lean_object* v_res_1540_; 
v_t_boxed_1539_ = lean_unbox(v_t_1536_);
v_res_1540_ = l_Std_Tactic_BVDecide_BVBinPred_ctorElim(v_motive_1534_, v_ctorIdx_1535_, v_t_boxed_1539_, v_h_1537_, v_k_1538_);
lean_dec(v_k_1538_);
lean_dec(v_ctorIdx_1535_);
return v_res_1540_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eq_elim___redArg(lean_object* v_eq_1541_){
_start:
{
lean_inc(v_eq_1541_);
return v_eq_1541_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eq_elim___redArg___boxed(lean_object* v_eq_1542_){
_start:
{
lean_object* v_res_1543_; 
v_res_1543_ = l_Std_Tactic_BVDecide_BVBinPred_eq_elim___redArg(v_eq_1542_);
lean_dec(v_eq_1542_);
return v_res_1543_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eq_elim(lean_object* v_motive_1544_, uint8_t v_t_1545_, lean_object* v_h_1546_, lean_object* v_eq_1547_){
_start:
{
lean_inc(v_eq_1547_);
return v_eq_1547_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eq_elim___boxed(lean_object* v_motive_1548_, lean_object* v_t_1549_, lean_object* v_h_1550_, lean_object* v_eq_1551_){
_start:
{
uint8_t v_t_boxed_1552_; lean_object* v_res_1553_; 
v_t_boxed_1552_ = lean_unbox(v_t_1549_);
v_res_1553_ = l_Std_Tactic_BVDecide_BVBinPred_eq_elim(v_motive_1548_, v_t_boxed_1552_, v_h_1550_, v_eq_1551_);
lean_dec(v_eq_1551_);
return v_res_1553_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ult_elim___redArg(lean_object* v_ult_1554_){
_start:
{
lean_inc(v_ult_1554_);
return v_ult_1554_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ult_elim___redArg___boxed(lean_object* v_ult_1555_){
_start:
{
lean_object* v_res_1556_; 
v_res_1556_ = l_Std_Tactic_BVDecide_BVBinPred_ult_elim___redArg(v_ult_1555_);
lean_dec(v_ult_1555_);
return v_res_1556_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ult_elim(lean_object* v_motive_1557_, uint8_t v_t_1558_, lean_object* v_h_1559_, lean_object* v_ult_1560_){
_start:
{
lean_inc(v_ult_1560_);
return v_ult_1560_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ult_elim___boxed(lean_object* v_motive_1561_, lean_object* v_t_1562_, lean_object* v_h_1563_, lean_object* v_ult_1564_){
_start:
{
uint8_t v_t_boxed_1565_; lean_object* v_res_1566_; 
v_t_boxed_1565_ = lean_unbox(v_t_1562_);
v_res_1566_ = l_Std_Tactic_BVDecide_BVBinPred_ult_elim(v_motive_1561_, v_t_boxed_1565_, v_h_1563_, v_ult_1564_);
lean_dec(v_ult_1564_);
return v_res_1566_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVBinPred_ofNat(lean_object* v_n_1567_){
_start:
{
lean_object* v___x_1568_; uint8_t v___x_1569_; 
v___x_1568_ = lean_unsigned_to_nat(0u);
v___x_1569_ = lean_nat_dec_le(v_n_1567_, v___x_1568_);
if (v___x_1569_ == 0)
{
uint8_t v___x_1570_; 
v___x_1570_ = 1;
return v___x_1570_;
}
else
{
uint8_t v___x_1571_; 
v___x_1571_ = 0;
return v___x_1571_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_ofNat___boxed(lean_object* v_n_1572_){
_start:
{
uint8_t v_res_1573_; lean_object* v_r_1574_; 
v_res_1573_ = l_Std_Tactic_BVDecide_BVBinPred_ofNat(v_n_1572_);
lean_dec(v_n_1572_);
v_r_1574_ = lean_box(v_res_1573_);
return v_r_1574_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVBinPred(uint8_t v_x_1575_, uint8_t v_y_1576_){
_start:
{
lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; uint8_t v___x_1581_; 
v___x_1577_ = lean_box(v_x_1575_);
v___x_1578_ = lean_obj_tag_nat(v___x_1577_);
lean_dec(v___x_1577_);
v___x_1579_ = lean_box(v_y_1576_);
v___x_1580_ = lean_obj_tag_nat(v___x_1579_);
lean_dec(v___x_1579_);
v___x_1581_ = lean_nat_dec_eq(v___x_1578_, v___x_1580_);
return v___x_1581_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVBinPred___boxed(lean_object* v_x_1582_, lean_object* v_y_1583_){
_start:
{
uint8_t v_x_23__boxed_1584_; uint8_t v_y_24__boxed_1585_; uint8_t v_res_1586_; lean_object* v_r_1587_; 
v_x_23__boxed_1584_ = lean_unbox(v_x_1582_);
v_y_24__boxed_1585_ = lean_unbox(v_y_1583_);
v_res_1586_ = l_Std_Tactic_BVDecide_instDecidableEqBVBinPred(v_x_23__boxed_1584_, v_y_24__boxed_1585_);
v_r_1587_ = lean_box(v_res_1586_);
return v_r_1587_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVBinPred_hash(uint8_t v_t_1588_){
_start:
{
if (v_t_1588_ == 0)
{
uint64_t v___x_1589_; 
v___x_1589_ = 0ULL;
return v___x_1589_;
}
else
{
uint64_t v___x_1590_; 
v___x_1590_ = 1ULL;
return v___x_1590_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVBinPred_hash___boxed(lean_object* v_t_1591_){
_start:
{
uint8_t v_t_boxed_1592_; uint64_t v_res_1593_; lean_object* v_r_1594_; 
v_t_boxed_1592_ = lean_unbox(v_t_1591_);
v_res_1593_ = l_Std_Tactic_BVDecide_instHashableBVBinPred_hash(v_t_boxed_1592_);
v_r_1594_ = lean_box_uint64(v_res_1593_);
return v_r_1594_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_toString(uint8_t v_x_1599_){
_start:
{
if (v_x_1599_ == 0)
{
lean_object* v___x_1600_; 
v___x_1600_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinPred_toString___closed__0));
return v___x_1600_;
}
else
{
lean_object* v___x_1601_; 
v___x_1601_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinPred_toString___closed__1));
return v___x_1601_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_toString___boxed(lean_object* v_x_1602_){
_start:
{
uint8_t v_x_22__boxed_1603_; lean_object* v_res_1604_; 
v_x_22__boxed_1603_ = lean_unbox(v_x_1602_);
v_res_1604_ = l_Std_Tactic_BVDecide_BVBinPred_toString(v_x_22__boxed_1603_);
return v_res_1604_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVBinPred_eval___redArg(uint8_t v_x_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_){
_start:
{
if (v_x_1607_ == 0)
{
uint8_t v___x_1610_; 
v___x_1610_ = lean_nat_dec_eq(v_a_1608_, v_a_1609_);
return v___x_1610_;
}
else
{
uint8_t v___x_1611_; 
v___x_1611_ = lean_nat_dec_lt(v_a_1608_, v_a_1609_);
return v___x_1611_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eval___redArg___boxed(lean_object* v_x_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_){
_start:
{
uint8_t v_x_70__boxed_1615_; uint8_t v_res_1616_; lean_object* v_r_1617_; 
v_x_70__boxed_1615_ = lean_unbox(v_x_1612_);
v_res_1616_ = l_Std_Tactic_BVDecide_BVBinPred_eval___redArg(v_x_70__boxed_1615_, v_a_1613_, v_a_1614_);
lean_dec(v_a_1614_);
lean_dec(v_a_1613_);
v_r_1617_ = lean_box(v_res_1616_);
return v_r_1617_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVBinPred_eval(lean_object* v_w_1618_, uint8_t v_x_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_){
_start:
{
uint8_t v___x_1622_; 
v___x_1622_ = l_Std_Tactic_BVDecide_BVBinPred_eval___redArg(v_x_1619_, v_a_1620_, v_a_1621_);
return v___x_1622_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVBinPred_eval___boxed(lean_object* v_w_1623_, lean_object* v_x_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_){
_start:
{
uint8_t v_x_83__boxed_1627_; uint8_t v_res_1628_; lean_object* v_r_1629_; 
v_x_83__boxed_1627_ = lean_unbox(v_x_1624_);
v_res_1628_ = l_Std_Tactic_BVDecide_BVBinPred_eval(v_w_1623_, v_x_83__boxed_1627_, v_a_1625_, v_a_1626_);
lean_dec(v_a_1626_);
lean_dec(v_a_1625_);
lean_dec(v_w_1623_);
v_r_1629_ = lean_box(v_res_1628_);
return v_r_1629_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorIdx___impl(lean_object* v_x_1630_){
_start:
{
lean_object* v___x_1631_; 
v___x_1631_ = lean_obj_tag_nat(v_x_1630_);
return v___x_1631_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorIdx___impl___boxed(lean_object* v_x_1632_){
_start:
{
lean_object* v_res_1633_; 
v_res_1633_ = l_Std_Tactic_BVDecide_BVPred_ctorIdx___impl(v_x_1632_);
lean_dec_ref(v_x_1632_);
return v_res_1633_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorElim___redArg(lean_object* v_t_1634_, lean_object* v_k_1635_){
_start:
{
if (lean_ptr_tag(v_t_1634_) == 0)
{
lean_object* v_w_1636_; lean_object* v_lhs_1637_; uint8_t v_op_1638_; lean_object* v_rhs_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
v_w_1636_ = lean_ctor_get(v_t_1634_, 0);
lean_inc(v_w_1636_);
v_lhs_1637_ = lean_ctor_get(v_t_1634_, 1);
lean_inc_ref(v_lhs_1637_);
v_op_1638_ = lean_ctor_get_uint8(v_t_1634_, sizeof(void*)*3);
v_rhs_1639_ = lean_ctor_get(v_t_1634_, 2);
lean_inc_ref(v_rhs_1639_);
lean_dec_ref_known(v_t_1634_, 3);
v___x_1640_ = lean_box(v_op_1638_);
v___x_1641_ = lean_apply_4(v_k_1635_, v_w_1636_, v_lhs_1637_, v___x_1640_, v_rhs_1639_);
return v___x_1641_;
}
else
{
lean_object* v_w_1642_; lean_object* v_expr_1643_; lean_object* v_idx_1644_; lean_object* v___x_1645_; 
v_w_1642_ = lean_ctor_get(v_t_1634_, 0);
lean_inc(v_w_1642_);
v_expr_1643_ = lean_ctor_get(v_t_1634_, 1);
lean_inc_ref(v_expr_1643_);
v_idx_1644_ = lean_ctor_get(v_t_1634_, 2);
lean_inc(v_idx_1644_);
lean_dec_ref_known(v_t_1634_, 3);
v___x_1645_ = lean_apply_3(v_k_1635_, v_w_1642_, v_expr_1643_, v_idx_1644_);
return v___x_1645_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorElim(lean_object* v_motive_1646_, lean_object* v_ctorIdx_1647_, lean_object* v_t_1648_, lean_object* v_h_1649_, lean_object* v_k_1650_){
_start:
{
lean_object* v___x_1651_; 
v___x_1651_ = l_Std_Tactic_BVDecide_BVPred_ctorElim___redArg(v_t_1648_, v_k_1650_);
return v___x_1651_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ctorElim___boxed(lean_object* v_motive_1652_, lean_object* v_ctorIdx_1653_, lean_object* v_t_1654_, lean_object* v_h_1655_, lean_object* v_k_1656_){
_start:
{
lean_object* v_res_1657_; 
v_res_1657_ = l_Std_Tactic_BVDecide_BVPred_ctorElim(v_motive_1652_, v_ctorIdx_1653_, v_t_1654_, v_h_1655_, v_k_1656_);
lean_dec(v_ctorIdx_1653_);
return v_res_1657_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_bin_elim___redArg(lean_object* v_t_1658_, lean_object* v_bin_1659_){
_start:
{
lean_object* v___x_1660_; 
v___x_1660_ = l_Std_Tactic_BVDecide_BVPred_ctorElim___redArg(v_t_1658_, v_bin_1659_);
return v___x_1660_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_bin_elim(lean_object* v_motive_1661_, lean_object* v_t_1662_, lean_object* v_h_1663_, lean_object* v_bin_1664_){
_start:
{
lean_object* v___x_1665_; 
v___x_1665_ = l_Std_Tactic_BVDecide_BVPred_ctorElim___redArg(v_t_1662_, v_bin_1664_);
return v___x_1665_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_getLsbD_elim___redArg(lean_object* v_t_1666_, lean_object* v_getLsbD_1667_){
_start:
{
lean_object* v___x_1668_; 
v___x_1668_ = l_Std_Tactic_BVDecide_BVPred_ctorElim___redArg(v_t_1666_, v_getLsbD_1667_);
return v___x_1668_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_getLsbD_elim(lean_object* v_motive_1669_, lean_object* v_t_1670_, lean_object* v_h_1671_, lean_object* v_getLsbD_1672_){
_start:
{
lean_object* v___x_1673_; 
v___x_1673_ = l_Std_Tactic_BVDecide_BVPred_ctorElim___redArg(v_t_1670_, v_getLsbD_1672_);
return v___x_1673_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVPred_decEq(lean_object* v_x_1674_, lean_object* v_x_1675_){
_start:
{
if (lean_ptr_tag(v_x_1674_) == 0)
{
if (lean_ptr_tag(v_x_1675_) == 0)
{
lean_object* v_w_1676_; lean_object* v_lhs_1677_; uint8_t v_op_1678_; lean_object* v_rhs_1679_; lean_object* v_w_1680_; lean_object* v_lhs_1681_; uint8_t v_op_1682_; lean_object* v_rhs_1683_; uint8_t v___x_1684_; 
v_w_1676_ = lean_ctor_get(v_x_1674_, 0);
v_lhs_1677_ = lean_ctor_get(v_x_1674_, 1);
v_op_1678_ = lean_ctor_get_uint8(v_x_1674_, sizeof(void*)*3);
v_rhs_1679_ = lean_ctor_get(v_x_1674_, 2);
v_w_1680_ = lean_ctor_get(v_x_1675_, 0);
v_lhs_1681_ = lean_ctor_get(v_x_1675_, 1);
v_op_1682_ = lean_ctor_get_uint8(v_x_1675_, sizeof(void*)*3);
v_rhs_1683_ = lean_ctor_get(v_x_1675_, 2);
v___x_1684_ = lean_nat_dec_eq(v_w_1676_, v_w_1680_);
if (v___x_1684_ == 0)
{
return v___x_1684_;
}
else
{
uint8_t v___x_1685_; 
v___x_1685_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_lhs_1677_, v_lhs_1681_);
if (v___x_1685_ == 0)
{
return v___x_1685_;
}
else
{
lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; uint8_t v___x_1690_; 
v___x_1686_ = lean_box(v_op_1678_);
v___x_1687_ = lean_obj_tag_nat(v___x_1686_);
lean_dec(v___x_1686_);
v___x_1688_ = lean_box(v_op_1682_);
v___x_1689_ = lean_obj_tag_nat(v___x_1688_);
lean_dec(v___x_1688_);
v___x_1690_ = lean_nat_dec_eq(v___x_1687_, v___x_1689_);
if (v___x_1690_ == 0)
{
return v___x_1690_;
}
else
{
uint8_t v___x_1691_; 
v___x_1691_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_rhs_1679_, v_rhs_1683_);
return v___x_1691_;
}
}
}
}
else
{
uint8_t v___x_1692_; 
v___x_1692_ = 0;
return v___x_1692_;
}
}
else
{
if (lean_ptr_tag(v_x_1675_) == 0)
{
uint8_t v___x_1693_; 
v___x_1693_ = 0;
return v___x_1693_;
}
else
{
lean_object* v_w_1694_; lean_object* v_expr_1695_; lean_object* v_idx_1696_; lean_object* v_w_1697_; lean_object* v_expr_1698_; lean_object* v_idx_1699_; uint8_t v___x_1700_; 
v_w_1694_ = lean_ctor_get(v_x_1674_, 0);
v_expr_1695_ = lean_ctor_get(v_x_1674_, 1);
v_idx_1696_ = lean_ctor_get(v_x_1674_, 2);
v_w_1697_ = lean_ctor_get(v_x_1675_, 0);
v_expr_1698_ = lean_ctor_get(v_x_1675_, 1);
v_idx_1699_ = lean_ctor_get(v_x_1675_, 2);
v___x_1700_ = lean_nat_dec_eq(v_w_1694_, v_w_1697_);
if (v___x_1700_ == 0)
{
return v___x_1700_;
}
else
{
uint8_t v___x_1701_; 
v___x_1701_ = l_Std_Tactic_BVDecide_BVExpr_decEq___redArg(v_expr_1695_, v_expr_1698_);
if (v___x_1701_ == 0)
{
return v___x_1701_;
}
else
{
uint8_t v___x_1702_; 
v___x_1702_ = lean_nat_dec_eq(v_idx_1696_, v_idx_1699_);
return v___x_1702_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVPred_decEq___boxed(lean_object* v_x_1703_, lean_object* v_x_1704_){
_start:
{
uint8_t v_res_1705_; lean_object* v_r_1706_; 
v_res_1705_ = l_Std_Tactic_BVDecide_instDecidableEqBVPred_decEq(v_x_1703_, v_x_1704_);
lean_dec_ref(v_x_1704_);
lean_dec_ref(v_x_1703_);
v_r_1706_ = lean_box(v_res_1705_);
return v_r_1706_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqBVPred(lean_object* v_x_1707_, lean_object* v_x_1708_){
_start:
{
uint8_t v___x_1709_; 
v___x_1709_ = l_Std_Tactic_BVDecide_instDecidableEqBVPred_decEq(v_x_1707_, v_x_1708_);
return v___x_1709_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqBVPred___boxed(lean_object* v_x_1710_, lean_object* v_x_1711_){
_start:
{
uint8_t v_res_1712_; lean_object* v_r_1713_; 
v_res_1712_ = l_Std_Tactic_BVDecide_instDecidableEqBVPred(v_x_1710_, v_x_1711_);
lean_dec_ref(v_x_1711_);
lean_dec_ref(v_x_1710_);
v_r_1713_ = lean_box(v_res_1712_);
return v_r_1713_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableBVPred_hash(lean_object* v_t_1714_){
_start:
{
if (lean_ptr_tag(v_t_1714_) == 0)
{
lean_object* v_w_1715_; lean_object* v_lhs_1716_; uint8_t v_op_1717_; lean_object* v_rhs_1718_; uint64_t v___x_1719_; uint64_t v___x_1720_; uint64_t v___x_1721_; uint64_t v___y_1723_; 
v_w_1715_ = lean_ctor_get(v_t_1714_, 0);
v_lhs_1716_ = lean_ctor_get(v_t_1714_, 1);
v_op_1717_ = lean_ctor_get_uint8(v_t_1714_, sizeof(void*)*3);
v_rhs_1718_ = lean_ctor_get(v_t_1714_, 2);
v___x_1719_ = 0ULL;
v___x_1720_ = lean_uint64_of_nat(v_w_1715_);
v___x_1721_ = lean_uint64_mix_hash(v___x_1719_, v___x_1720_);
switch(lean_ptr_tag(v_lhs_1716_))
{
case 0:
{
uint64_t v_hashCode_1739_; 
v_hashCode_1739_ = lean_ctor_get_uint64(v_lhs_1716_, sizeof(void*)*2);
v___y_1723_ = v_hashCode_1739_;
goto v___jp_1722_;
}
case 1:
{
uint64_t v_hashCode_1740_; 
v_hashCode_1740_ = lean_ctor_get_uint64(v_lhs_1716_, sizeof(void*)*2);
v___y_1723_ = v_hashCode_1740_;
goto v___jp_1722_;
}
case 3:
{
uint64_t v_hashCode_1741_; 
v_hashCode_1741_ = lean_ctor_get_uint64(v_lhs_1716_, sizeof(void*)*3);
v___y_1723_ = v_hashCode_1741_;
goto v___jp_1722_;
}
case 4:
{
uint64_t v_hashCode_1742_; 
v_hashCode_1742_ = lean_ctor_get_uint64(v_lhs_1716_, sizeof(void*)*3);
v___y_1723_ = v_hashCode_1742_;
goto v___jp_1722_;
}
case 5:
{
uint64_t v_hashCode_1743_; 
v_hashCode_1743_ = lean_ctor_get_uint64(v_lhs_1716_, sizeof(void*)*5);
v___y_1723_ = v_hashCode_1743_;
goto v___jp_1722_;
}
default: 
{
uint64_t v_hashCode_1744_; 
v_hashCode_1744_ = lean_ctor_get_uint64(v_lhs_1716_, sizeof(void*)*4);
v___y_1723_ = v_hashCode_1744_;
goto v___jp_1722_;
}
}
v___jp_1722_:
{
uint64_t v___x_1724_; uint64_t v___x_1725_; uint64_t v___x_1726_; 
v___x_1724_ = lean_uint64_mix_hash(v___x_1721_, v___y_1723_);
v___x_1725_ = l_Std_Tactic_BVDecide_instHashableBVBinPred_hash(v_op_1717_);
v___x_1726_ = lean_uint64_mix_hash(v___x_1724_, v___x_1725_);
switch(lean_ptr_tag(v_rhs_1718_))
{
case 0:
{
uint64_t v_hashCode_1727_; uint64_t v___x_1728_; 
v_hashCode_1727_ = lean_ctor_get_uint64(v_rhs_1718_, sizeof(void*)*2);
v___x_1728_ = lean_uint64_mix_hash(v___x_1726_, v_hashCode_1727_);
return v___x_1728_;
}
case 1:
{
uint64_t v_hashCode_1729_; uint64_t v___x_1730_; 
v_hashCode_1729_ = lean_ctor_get_uint64(v_rhs_1718_, sizeof(void*)*2);
v___x_1730_ = lean_uint64_mix_hash(v___x_1726_, v_hashCode_1729_);
return v___x_1730_;
}
case 3:
{
uint64_t v_hashCode_1731_; uint64_t v___x_1732_; 
v_hashCode_1731_ = lean_ctor_get_uint64(v_rhs_1718_, sizeof(void*)*3);
v___x_1732_ = lean_uint64_mix_hash(v___x_1726_, v_hashCode_1731_);
return v___x_1732_;
}
case 4:
{
uint64_t v_hashCode_1733_; uint64_t v___x_1734_; 
v_hashCode_1733_ = lean_ctor_get_uint64(v_rhs_1718_, sizeof(void*)*3);
v___x_1734_ = lean_uint64_mix_hash(v___x_1726_, v_hashCode_1733_);
return v___x_1734_;
}
case 5:
{
uint64_t v_hashCode_1735_; uint64_t v___x_1736_; 
v_hashCode_1735_ = lean_ctor_get_uint64(v_rhs_1718_, sizeof(void*)*5);
v___x_1736_ = lean_uint64_mix_hash(v___x_1726_, v_hashCode_1735_);
return v___x_1736_;
}
default: 
{
uint64_t v_hashCode_1737_; uint64_t v___x_1738_; 
v_hashCode_1737_ = lean_ctor_get_uint64(v_rhs_1718_, sizeof(void*)*4);
v___x_1738_ = lean_uint64_mix_hash(v___x_1726_, v_hashCode_1737_);
return v___x_1738_;
}
}
}
}
else
{
lean_object* v_w_1745_; lean_object* v_expr_1746_; lean_object* v_idx_1747_; uint64_t v___x_1748_; uint64_t v___x_1749_; uint64_t v___x_1750_; uint64_t v___y_1752_; 
v_w_1745_ = lean_ctor_get(v_t_1714_, 0);
v_expr_1746_ = lean_ctor_get(v_t_1714_, 1);
v_idx_1747_ = lean_ctor_get(v_t_1714_, 2);
v___x_1748_ = 1ULL;
v___x_1749_ = lean_uint64_of_nat(v_w_1745_);
v___x_1750_ = lean_uint64_mix_hash(v___x_1748_, v___x_1749_);
switch(lean_ptr_tag(v_expr_1746_))
{
case 0:
{
uint64_t v_hashCode_1756_; 
v_hashCode_1756_ = lean_ctor_get_uint64(v_expr_1746_, sizeof(void*)*2);
v___y_1752_ = v_hashCode_1756_;
goto v___jp_1751_;
}
case 1:
{
uint64_t v_hashCode_1757_; 
v_hashCode_1757_ = lean_ctor_get_uint64(v_expr_1746_, sizeof(void*)*2);
v___y_1752_ = v_hashCode_1757_;
goto v___jp_1751_;
}
case 3:
{
uint64_t v_hashCode_1758_; 
v_hashCode_1758_ = lean_ctor_get_uint64(v_expr_1746_, sizeof(void*)*3);
v___y_1752_ = v_hashCode_1758_;
goto v___jp_1751_;
}
case 4:
{
uint64_t v_hashCode_1759_; 
v_hashCode_1759_ = lean_ctor_get_uint64(v_expr_1746_, sizeof(void*)*3);
v___y_1752_ = v_hashCode_1759_;
goto v___jp_1751_;
}
case 5:
{
uint64_t v_hashCode_1760_; 
v_hashCode_1760_ = lean_ctor_get_uint64(v_expr_1746_, sizeof(void*)*5);
v___y_1752_ = v_hashCode_1760_;
goto v___jp_1751_;
}
default: 
{
uint64_t v_hashCode_1761_; 
v_hashCode_1761_ = lean_ctor_get_uint64(v_expr_1746_, sizeof(void*)*4);
v___y_1752_ = v_hashCode_1761_;
goto v___jp_1751_;
}
}
v___jp_1751_:
{
uint64_t v___x_1753_; uint64_t v___x_1754_; uint64_t v___x_1755_; 
v___x_1753_ = lean_uint64_mix_hash(v___x_1750_, v___y_1752_);
v___x_1754_ = lean_uint64_of_nat(v_idx_1747_);
v___x_1755_ = lean_uint64_mix_hash(v___x_1753_, v___x_1754_);
return v___x_1755_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableBVPred_hash___boxed(lean_object* v_t_1762_){
_start:
{
uint64_t v_res_1763_; lean_object* v_r_1764_; 
v_res_1763_ = l_Std_Tactic_BVDecide_instHashableBVPred_hash(v_t_1762_);
lean_dec_ref(v_t_1762_);
v_r_1764_ = lean_box_uint64(v_res_1763_);
return v_r_1764_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_toString(lean_object* v_x_1767_){
_start:
{
if (lean_ptr_tag(v_x_1767_) == 0)
{
lean_object* v_w_1768_; lean_object* v_lhs_1769_; uint8_t v_op_1770_; lean_object* v_rhs_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; 
v_w_1768_ = lean_ctor_get(v_x_1767_, 0);
lean_inc(v_w_1768_);
v_lhs_1769_ = lean_ctor_get(v_x_1767_, 1);
lean_inc_ref(v_lhs_1769_);
v_op_1770_ = lean_ctor_get_uint8(v_x_1767_, sizeof(void*)*3);
v_rhs_1771_ = lean_ctor_get(v_x_1767_, 2);
lean_inc_ref(v_rhs_1771_);
lean_dec_ref_known(v_x_1767_, 3);
v___x_1772_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_1773_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1768_, v_lhs_1769_);
v___x_1774_ = lean_string_append(v___x_1772_, v___x_1773_);
lean_dec_ref(v___x_1773_);
v___x_1775_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__2));
v___x_1776_ = lean_string_append(v___x_1774_, v___x_1775_);
v___x_1777_ = l_Std_Tactic_BVDecide_BVBinPred_toString(v_op_1770_);
v___x_1778_ = lean_string_append(v___x_1776_, v___x_1777_);
lean_dec_ref(v___x_1777_);
v___x_1779_ = lean_string_append(v___x_1778_, v___x_1775_);
v___x_1780_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1768_, v_rhs_1771_);
lean_dec(v_w_1768_);
v___x_1781_ = lean_string_append(v___x_1779_, v___x_1780_);
lean_dec_ref(v___x_1780_);
v___x_1782_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_1783_ = lean_string_append(v___x_1781_, v___x_1782_);
return v___x_1783_;
}
else
{
lean_object* v_w_1784_; lean_object* v_expr_1785_; lean_object* v_idx_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; 
v_w_1784_ = lean_ctor_get(v_x_1767_, 0);
lean_inc(v_w_1784_);
v_expr_1785_ = lean_ctor_get(v_x_1767_, 1);
lean_inc_ref(v_expr_1785_);
v_idx_1786_ = lean_ctor_get(v_x_1767_, 2);
lean_inc(v_idx_1786_);
lean_dec_ref_known(v_x_1767_, 3);
v___x_1787_ = l_Std_Tactic_BVDecide_BVExpr_toString(v_w_1784_, v_expr_1785_);
lean_dec(v_w_1784_);
v___x_1788_ = ((lean_object*)(l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__1));
v___x_1789_ = lean_string_append(v___x_1787_, v___x_1788_);
v___x_1790_ = l_Nat_reprFast(v_idx_1786_);
lean_dec(v_idx_1786_);
v___x_1791_ = lean_string_append(v___x_1789_, v___x_1790_);
lean_dec_ref(v___x_1790_);
v___x_1792_ = ((lean_object*)(l_Std_Tactic_BVDecide_instToStringBVBit___lam__0___closed__2));
v___x_1793_ = lean_string_append(v___x_1791_, v___x_1792_);
return v___x_1793_;
}
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVPred_eval(lean_object* v_assign_1796_, lean_object* v_x_1797_){
_start:
{
if (lean_ptr_tag(v_x_1797_) == 0)
{
lean_object* v_w_1798_; lean_object* v_lhs_1799_; uint8_t v_op_1800_; lean_object* v_rhs_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; uint8_t v___x_1804_; 
v_w_1798_ = lean_ctor_get(v_x_1797_, 0);
lean_inc_n(v_w_1798_, 2);
v_lhs_1799_ = lean_ctor_get(v_x_1797_, 1);
lean_inc_ref(v_lhs_1799_);
v_op_1800_ = lean_ctor_get_uint8(v_x_1797_, sizeof(void*)*3);
v_rhs_1801_ = lean_ctor_get(v_x_1797_, 2);
lean_inc_ref(v_rhs_1801_);
lean_dec_ref_known(v_x_1797_, 3);
v___x_1802_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1798_, v_assign_1796_, v_lhs_1799_);
v___x_1803_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1798_, v_assign_1796_, v_rhs_1801_);
v___x_1804_ = l_Std_Tactic_BVDecide_BVBinPred_eval___redArg(v_op_1800_, v___x_1802_, v___x_1803_);
lean_dec(v___x_1803_);
lean_dec(v___x_1802_);
return v___x_1804_;
}
else
{
lean_object* v_w_1805_; lean_object* v_expr_1806_; lean_object* v_idx_1807_; lean_object* v___x_1808_; uint8_t v___x_1809_; 
v_w_1805_ = lean_ctor_get(v_x_1797_, 0);
lean_inc(v_w_1805_);
v_expr_1806_ = lean_ctor_get(v_x_1797_, 1);
lean_inc_ref(v_expr_1806_);
v_idx_1807_ = lean_ctor_get(v_x_1797_, 2);
lean_inc(v_idx_1807_);
lean_dec_ref_known(v_x_1797_, 3);
v___x_1808_ = l_Std_Tactic_BVDecide_BVExpr_eval(v_w_1805_, v_assign_1796_, v_expr_1806_);
v___x_1809_ = l_Nat_testBit(v___x_1808_, v_idx_1807_);
lean_dec(v_idx_1807_);
lean_dec(v___x_1808_);
return v___x_1809_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_eval___boxed(lean_object* v_assign_1810_, lean_object* v_x_1811_){
_start:
{
uint8_t v_res_1812_; lean_object* v_r_1813_; 
v_res_1812_ = l_Std_Tactic_BVDecide_BVPred_eval(v_assign_1810_, v_x_1811_);
lean_dec_ref(v_assign_1810_);
v_r_1813_ = lean_box(v_res_1812_);
return v_r_1813_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_eq(lean_object* v_w_1814_, lean_object* v_lhs_1815_, lean_object* v_rhs_1816_){
_start:
{
uint8_t v___x_1817_; lean_object* v___x_1818_; 
v___x_1817_ = 0;
v___x_1818_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1818_, 0, v_w_1814_);
lean_ctor_set(v___x_1818_, 1, v_lhs_1815_);
lean_ctor_set(v___x_1818_, 2, v_rhs_1816_);
lean_ctor_set_uint8(v___x_1818_, sizeof(void*)*3, v___x_1817_);
return v___x_1818_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVPred_ult(lean_object* v_w_1819_, lean_object* v_lhs_1820_, lean_object* v_rhs_1821_){
_start:
{
uint8_t v___x_1822_; lean_object* v___x_1823_; 
v___x_1822_ = 1;
v___x_1823_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1823_, 0, v_w_1819_);
lean_ctor_set(v___x_1823_, 1, v_lhs_1820_);
lean_ctor_set(v___x_1823_, 2, v_rhs_1821_);
lean_ctor_set_uint8(v___x_1823_, sizeof(void*)*3, v___x_1822_);
return v___x_1823_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorIdx___impl(uint8_t v_x_1824_){
_start:
{
lean_object* v___x_1825_; lean_object* v___x_1826_; 
v___x_1825_ = lean_box(v_x_1824_);
v___x_1826_ = lean_obj_tag_nat(v___x_1825_);
lean_dec(v___x_1825_);
return v___x_1826_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorIdx___impl___boxed(lean_object* v_x_1827_){
_start:
{
uint8_t v_x_4__boxed_1828_; lean_object* v_res_1829_; 
v_x_4__boxed_1828_ = lean_unbox(v_x_1827_);
v_res_1829_ = l_Std_Tactic_BVDecide_Gate_ctorIdx___impl(v_x_4__boxed_1828_);
return v_res_1829_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorElim___redArg(lean_object* v_k_1830_){
_start:
{
lean_inc(v_k_1830_);
return v_k_1830_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorElim___redArg___boxed(lean_object* v_k_1831_){
_start:
{
lean_object* v_res_1832_; 
v_res_1832_ = l_Std_Tactic_BVDecide_Gate_ctorElim___redArg(v_k_1831_);
lean_dec(v_k_1831_);
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorElim(lean_object* v_motive_1833_, lean_object* v_ctorIdx_1834_, uint8_t v_t_1835_, lean_object* v_h_1836_, lean_object* v_k_1837_){
_start:
{
lean_inc(v_k_1837_);
return v_k_1837_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ctorElim___boxed(lean_object* v_motive_1838_, lean_object* v_ctorIdx_1839_, lean_object* v_t_1840_, lean_object* v_h_1841_, lean_object* v_k_1842_){
_start:
{
uint8_t v_t_boxed_1843_; lean_object* v_res_1844_; 
v_t_boxed_1843_ = lean_unbox(v_t_1840_);
v_res_1844_ = l_Std_Tactic_BVDecide_Gate_ctorElim(v_motive_1838_, v_ctorIdx_1839_, v_t_boxed_1843_, v_h_1841_, v_k_1842_);
lean_dec(v_k_1842_);
lean_dec(v_ctorIdx_1839_);
return v_res_1844_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_and_elim___redArg(lean_object* v_and_1845_){
_start:
{
lean_inc(v_and_1845_);
return v_and_1845_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_and_elim___redArg___boxed(lean_object* v_and_1846_){
_start:
{
lean_object* v_res_1847_; 
v_res_1847_ = l_Std_Tactic_BVDecide_Gate_and_elim___redArg(v_and_1846_);
lean_dec(v_and_1846_);
return v_res_1847_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_and_elim(lean_object* v_motive_1848_, uint8_t v_t_1849_, lean_object* v_h_1850_, lean_object* v_and_1851_){
_start:
{
lean_inc(v_and_1851_);
return v_and_1851_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_and_elim___boxed(lean_object* v_motive_1852_, lean_object* v_t_1853_, lean_object* v_h_1854_, lean_object* v_and_1855_){
_start:
{
uint8_t v_t_boxed_1856_; lean_object* v_res_1857_; 
v_t_boxed_1856_ = lean_unbox(v_t_1853_);
v_res_1857_ = l_Std_Tactic_BVDecide_Gate_and_elim(v_motive_1852_, v_t_boxed_1856_, v_h_1854_, v_and_1855_);
lean_dec(v_and_1855_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_xor_elim___redArg(lean_object* v_xor_1858_){
_start:
{
lean_inc(v_xor_1858_);
return v_xor_1858_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_xor_elim___redArg___boxed(lean_object* v_xor_1859_){
_start:
{
lean_object* v_res_1860_; 
v_res_1860_ = l_Std_Tactic_BVDecide_Gate_xor_elim___redArg(v_xor_1859_);
lean_dec(v_xor_1859_);
return v_res_1860_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_xor_elim(lean_object* v_motive_1861_, uint8_t v_t_1862_, lean_object* v_h_1863_, lean_object* v_xor_1864_){
_start:
{
lean_inc(v_xor_1864_);
return v_xor_1864_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_xor_elim___boxed(lean_object* v_motive_1865_, lean_object* v_t_1866_, lean_object* v_h_1867_, lean_object* v_xor_1868_){
_start:
{
uint8_t v_t_boxed_1869_; lean_object* v_res_1870_; 
v_t_boxed_1869_ = lean_unbox(v_t_1866_);
v_res_1870_ = l_Std_Tactic_BVDecide_Gate_xor_elim(v_motive_1865_, v_t_boxed_1869_, v_h_1867_, v_xor_1868_);
lean_dec(v_xor_1868_);
return v_res_1870_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_beq_elim___redArg(lean_object* v_beq_1871_){
_start:
{
lean_inc(v_beq_1871_);
return v_beq_1871_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_beq_elim___redArg___boxed(lean_object* v_beq_1872_){
_start:
{
lean_object* v_res_1873_; 
v_res_1873_ = l_Std_Tactic_BVDecide_Gate_beq_elim___redArg(v_beq_1872_);
lean_dec(v_beq_1872_);
return v_res_1873_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_beq_elim(lean_object* v_motive_1874_, uint8_t v_t_1875_, lean_object* v_h_1876_, lean_object* v_beq_1877_){
_start:
{
lean_inc(v_beq_1877_);
return v_beq_1877_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_beq_elim___boxed(lean_object* v_motive_1878_, lean_object* v_t_1879_, lean_object* v_h_1880_, lean_object* v_beq_1881_){
_start:
{
uint8_t v_t_boxed_1882_; lean_object* v_res_1883_; 
v_t_boxed_1882_ = lean_unbox(v_t_1879_);
v_res_1883_ = l_Std_Tactic_BVDecide_Gate_beq_elim(v_motive_1878_, v_t_boxed_1882_, v_h_1880_, v_beq_1881_);
lean_dec(v_beq_1881_);
return v_res_1883_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_or_elim___redArg(lean_object* v_or_1884_){
_start:
{
lean_inc(v_or_1884_);
return v_or_1884_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_or_elim___redArg___boxed(lean_object* v_or_1885_){
_start:
{
lean_object* v_res_1886_; 
v_res_1886_ = l_Std_Tactic_BVDecide_Gate_or_elim___redArg(v_or_1885_);
lean_dec(v_or_1885_);
return v_res_1886_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_or_elim(lean_object* v_motive_1887_, uint8_t v_t_1888_, lean_object* v_h_1889_, lean_object* v_or_1890_){
_start:
{
lean_inc(v_or_1890_);
return v_or_1890_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_or_elim___boxed(lean_object* v_motive_1891_, lean_object* v_t_1892_, lean_object* v_h_1893_, lean_object* v_or_1894_){
_start:
{
uint8_t v_t_boxed_1895_; lean_object* v_res_1896_; 
v_t_boxed_1895_ = lean_unbox(v_t_1892_);
v_res_1896_ = l_Std_Tactic_BVDecide_Gate_or_elim(v_motive_1891_, v_t_boxed_1895_, v_h_1893_, v_or_1894_);
lean_dec(v_or_1894_);
return v_res_1896_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_Gate_ofNat(lean_object* v_n_1897_){
_start:
{
lean_object* v___x_1898_; uint8_t v___x_1899_; 
v___x_1898_ = lean_unsigned_to_nat(1u);
v___x_1899_ = lean_nat_dec_le(v_n_1897_, v___x_1898_);
if (v___x_1899_ == 0)
{
lean_object* v___x_1900_; uint8_t v___x_1901_; 
v___x_1900_ = lean_unsigned_to_nat(2u);
v___x_1901_ = lean_nat_dec_le(v_n_1897_, v___x_1900_);
if (v___x_1901_ == 0)
{
uint8_t v___x_1902_; 
v___x_1902_ = 3;
return v___x_1902_;
}
else
{
uint8_t v___x_1903_; 
v___x_1903_ = 2;
return v___x_1903_;
}
}
else
{
lean_object* v___x_1904_; uint8_t v___x_1905_; 
v___x_1904_ = lean_unsigned_to_nat(0u);
v___x_1905_ = lean_nat_dec_le(v_n_1897_, v___x_1904_);
if (v___x_1905_ == 0)
{
uint8_t v___x_1906_; 
v___x_1906_ = 1;
return v___x_1906_;
}
else
{
uint8_t v___x_1907_; 
v___x_1907_ = 0;
return v___x_1907_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_ofNat___boxed(lean_object* v_n_1908_){
_start:
{
uint8_t v_res_1909_; lean_object* v_r_1910_; 
v_res_1909_ = l_Std_Tactic_BVDecide_Gate_ofNat(v_n_1908_);
lean_dec(v_n_1908_);
v_r_1910_ = lean_box(v_res_1909_);
return v_r_1910_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_instDecidableEqGate(uint8_t v_x_1911_, uint8_t v_y_1912_){
_start:
{
lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; uint8_t v___x_1917_; 
v___x_1913_ = lean_box(v_x_1911_);
v___x_1914_ = lean_obj_tag_nat(v___x_1913_);
lean_dec(v___x_1913_);
v___x_1915_ = lean_box(v_y_1912_);
v___x_1916_ = lean_obj_tag_nat(v___x_1915_);
lean_dec(v___x_1915_);
v___x_1917_ = lean_nat_dec_eq(v___x_1914_, v___x_1916_);
return v___x_1917_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instDecidableEqGate___boxed(lean_object* v_x_1918_, lean_object* v_y_1919_){
_start:
{
uint8_t v_x_23__boxed_1920_; uint8_t v_y_24__boxed_1921_; uint8_t v_res_1922_; lean_object* v_r_1923_; 
v_x_23__boxed_1920_ = lean_unbox(v_x_1918_);
v_y_24__boxed_1921_ = lean_unbox(v_y_1919_);
v_res_1922_ = l_Std_Tactic_BVDecide_instDecidableEqGate(v_x_23__boxed_1920_, v_y_24__boxed_1921_);
v_r_1923_ = lean_box(v_res_1922_);
return v_r_1923_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_instHashableGate_hash(uint8_t v_t_1924_){
_start:
{
switch(v_t_1924_)
{
case 0:
{
uint64_t v___x_1925_; 
v___x_1925_ = 0ULL;
return v___x_1925_;
}
case 1:
{
uint64_t v___x_1926_; 
v___x_1926_ = 1ULL;
return v___x_1926_;
}
case 2:
{
uint64_t v___x_1927_; 
v___x_1927_ = 2ULL;
return v___x_1927_;
}
case 3:
{
uint64_t v___x_1928_; 
v___x_1928_ = 3ULL;
return v___x_1928_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_instHashableGate_hash___boxed(lean_object* v_t_1929_){
_start:
{
uint8_t v_t_boxed_1930_; uint64_t v_res_1931_; lean_object* v_r_1932_; 
v_t_boxed_1930_ = lean_unbox(v_t_1929_);
v_res_1931_ = l_Std_Tactic_BVDecide_instHashableGate_hash(v_t_boxed_1930_);
v_r_1932_ = lean_box_uint64(v_res_1931_);
return v_r_1932_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_toString(uint8_t v_x_1936_){
_start:
{
switch(v_x_1936_)
{
case 0:
{
lean_object* v___x_1937_; 
v___x_1937_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__0));
return v___x_1937_;
}
case 1:
{
lean_object* v___x_1938_; 
v___x_1938_ = ((lean_object*)(l_Std_Tactic_BVDecide_Gate_toString___closed__0));
return v___x_1938_;
}
case 2:
{
lean_object* v___x_1939_; 
v___x_1939_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinPred_toString___closed__0));
return v___x_1939_;
}
case 3:
{
lean_object* v___x_1940_; 
v___x_1940_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVBinOp_toString___closed__1));
return v___x_1940_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_toString___boxed(lean_object* v_x_1941_){
_start:
{
uint8_t v_x_37__boxed_1942_; lean_object* v_res_1943_; 
v_x_37__boxed_1942_ = lean_unbox(v_x_1941_);
v_res_1943_ = l_Std_Tactic_BVDecide_Gate_toString(v_x_37__boxed_1942_);
return v_res_1943_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_Gate_eval(uint8_t v_x_1944_, uint8_t v_a_1945_, uint8_t v_a_1946_){
_start:
{
switch(v_x_1944_)
{
case 0:
{
if (v_a_1945_ == 0)
{
return v_a_1945_;
}
else
{
return v_a_1946_;
}
}
case 1:
{
if (v_a_1946_ == 0)
{
return v_a_1945_;
}
else
{
if (v_a_1945_ == 0)
{
return v_a_1946_;
}
else
{
uint8_t v___x_1947_; 
v___x_1947_ = 0;
return v___x_1947_;
}
}
}
case 2:
{
if (v_a_1946_ == 0)
{
if (v_a_1945_ == 0)
{
uint8_t v___x_1948_; 
v___x_1948_ = 1;
return v___x_1948_;
}
else
{
return v_a_1946_;
}
}
else
{
return v_a_1945_;
}
}
case 3:
{
if (v_a_1945_ == 0)
{
return v_a_1946_;
}
else
{
return v_a_1945_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_Gate_eval___boxed(lean_object* v_x_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_){
_start:
{
uint8_t v_x_179__boxed_1952_; uint8_t v_a_180__boxed_1953_; uint8_t v_a_181__boxed_1954_; uint8_t v_res_1955_; lean_object* v_r_1956_; 
v_x_179__boxed_1952_ = lean_unbox(v_x_1949_);
v_a_180__boxed_1953_ = lean_unbox(v_a_1950_);
v_a_181__boxed_1954_ = lean_unbox(v_a_1951_);
v_res_1955_ = l_Std_Tactic_BVDecide_Gate_eval(v_x_179__boxed_1952_, v_a_180__boxed_1953_, v_a_181__boxed_1954_);
v_r_1956_ = lean_box(v_res_1955_);
return v_r_1956_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorIdx___impl(lean_object* v_x_1957_){
_start:
{
lean_object* v___x_1958_; 
v___x_1958_ = lean_obj_tag_nat(v_x_1957_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorIdx___impl___boxed(lean_object* v_x_1959_){
_start:
{
lean_object* v_res_1960_; 
v_res_1960_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorIdx___impl(v_x_1959_);
lean_dec_ref(v_x_1959_);
return v_res_1960_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(lean_object* v_t_1961_, lean_object* v_k_1962_){
_start:
{
switch(lean_ptr_tag(v_t_1961_))
{
case 1:
{
uint8_t v_a_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; 
v_a_1963_ = lean_ctor_get_uint8(v_t_1961_, 0);
lean_dec_ref_known(v_t_1961_, 0);
v___x_1964_ = lean_box(v_a_1963_);
v___x_1965_ = lean_apply_1(v_k_1962_, v___x_1964_);
return v___x_1965_;
}
case 3:
{
uint8_t v_a_1966_; lean_object* v_a_1967_; lean_object* v_a_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; 
v_a_1966_ = lean_ctor_get_uint8(v_t_1961_, sizeof(void*)*2);
v_a_1967_ = lean_ctor_get(v_t_1961_, 0);
lean_inc_ref(v_a_1967_);
v_a_1968_ = lean_ctor_get(v_t_1961_, 1);
lean_inc_ref(v_a_1968_);
lean_dec_ref_known(v_t_1961_, 2);
v___x_1969_ = lean_box(v_a_1966_);
v___x_1970_ = lean_apply_3(v_k_1962_, v___x_1969_, v_a_1967_, v_a_1968_);
return v___x_1970_;
}
case 4:
{
lean_object* v_a_1971_; lean_object* v_a_1972_; lean_object* v_a_1973_; lean_object* v___x_1974_; 
v_a_1971_ = lean_ctor_get(v_t_1961_, 0);
lean_inc_ref(v_a_1971_);
v_a_1972_ = lean_ctor_get(v_t_1961_, 1);
lean_inc_ref(v_a_1972_);
v_a_1973_ = lean_ctor_get(v_t_1961_, 2);
lean_inc_ref(v_a_1973_);
lean_dec_ref_known(v_t_1961_, 3);
v___x_1974_ = lean_apply_3(v_k_1962_, v_a_1971_, v_a_1972_, v_a_1973_);
return v___x_1974_;
}
default: 
{
lean_object* v_a_1975_; lean_object* v___x_1976_; 
v_a_1975_ = lean_ctor_get(v_t_1961_, 0);
lean_inc_ref(v_a_1975_);
lean_dec_ref(v_t_1961_);
v___x_1976_ = lean_apply_1(v_k_1962_, v_a_1975_);
return v___x_1976_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim(lean_object* v_motive_1977_, lean_object* v_ctorIdx_1978_, lean_object* v_t_1979_, lean_object* v_h_1980_, lean_object* v_k_1981_){
_start:
{
lean_object* v___x_1982_; 
v___x_1982_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_1979_, v_k_1981_);
return v___x_1982_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___boxed(lean_object* v_motive_1983_, lean_object* v_ctorIdx_1984_, lean_object* v_t_1985_, lean_object* v_h_1986_, lean_object* v_k_1987_){
_start:
{
lean_object* v_res_1988_; 
v_res_1988_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim(v_motive_1983_, v_ctorIdx_1984_, v_t_1985_, v_h_1986_, v_k_1987_);
lean_dec(v_ctorIdx_1984_);
return v_res_1988_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_literal_elim___redArg(lean_object* v_t_1989_, lean_object* v_literal_1990_){
_start:
{
lean_object* v___x_1991_; 
v___x_1991_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_1989_, v_literal_1990_);
return v___x_1991_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_literal_elim(lean_object* v_motive_1992_, lean_object* v_t_1993_, lean_object* v_h_1994_, lean_object* v_literal_1995_){
_start:
{
lean_object* v___x_1996_; 
v___x_1996_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_1993_, v_literal_1995_);
return v___x_1996_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_const_elim___redArg(lean_object* v_t_1997_, lean_object* v_const_1998_){
_start:
{
lean_object* v___x_1999_; 
v___x_1999_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_1997_, v_const_1998_);
return v___x_1999_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_const_elim(lean_object* v_motive_2000_, lean_object* v_t_2001_, lean_object* v_h_2002_, lean_object* v_const_2003_){
_start:
{
lean_object* v___x_2004_; 
v___x_2004_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2001_, v_const_2003_);
return v___x_2004_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_not_elim___redArg(lean_object* v_t_2005_, lean_object* v_not_2006_){
_start:
{
lean_object* v___x_2007_; 
v___x_2007_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2005_, v_not_2006_);
return v___x_2007_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_not_elim(lean_object* v_motive_2008_, lean_object* v_t_2009_, lean_object* v_h_2010_, lean_object* v_not_2011_){
_start:
{
lean_object* v___x_2012_; 
v___x_2012_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2009_, v_not_2011_);
return v___x_2012_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_gate_elim___redArg(lean_object* v_t_2013_, lean_object* v_gate_2014_){
_start:
{
lean_object* v___x_2015_; 
v___x_2015_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2013_, v_gate_2014_);
return v___x_2015_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_gate_elim(lean_object* v_motive_2016_, lean_object* v_t_2017_, lean_object* v_h_2018_, lean_object* v_gate_2019_){
_start:
{
lean_object* v___x_2020_; 
v___x_2020_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2017_, v_gate_2019_);
return v___x_2020_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ite_elim___redArg(lean_object* v_t_2021_, lean_object* v_ite_2022_){
_start:
{
lean_object* v___x_2023_; 
v___x_2023_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2021_, v_ite_2022_);
return v___x_2023_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ite_elim(lean_object* v_motive_2024_, lean_object* v_t_2025_, lean_object* v_h_2026_, lean_object* v_ite_2027_){
_start:
{
lean_object* v___x_2028_; 
v___x_2028_ = l_Std_Tactic_BVDecide_BVLogicalExpr_ctorElim___redArg(v_t_2025_, v_ite_2027_);
return v___x_2028_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_casesOn___override___redArg(lean_object* v_t_2029_, lean_object* v_literal_2030_, lean_object* v_const_2031_, lean_object* v_not_2032_, lean_object* v_gate_2033_, lean_object* v_ite_2034_){
_start:
{
switch(lean_ptr_tag(v_t_2029_))
{
case 0:
{
lean_object* v_a_2035_; lean_object* v___x_2036_; 
lean_dec(v_ite_2034_);
lean_dec(v_gate_2033_);
lean_dec(v_not_2032_);
lean_dec(v_const_2031_);
v_a_2035_ = lean_ctor_get(v_t_2029_, 0);
lean_inc_ref(v_a_2035_);
lean_dec_ref_known(v_t_2029_, 1);
v___x_2036_ = lean_apply_1(v_literal_2030_, v_a_2035_);
return v___x_2036_;
}
case 1:
{
uint8_t v_a_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; 
lean_dec(v_ite_2034_);
lean_dec(v_gate_2033_);
lean_dec(v_not_2032_);
lean_dec(v_literal_2030_);
v_a_2037_ = lean_ctor_get_uint8(v_t_2029_, 8);
lean_dec_ref_known(v_t_2029_, 0);
v___x_2038_ = lean_box(v_a_2037_);
v___x_2039_ = lean_apply_1(v_const_2031_, v___x_2038_);
return v___x_2039_;
}
case 2:
{
lean_object* v_a_2040_; lean_object* v___x_2041_; 
lean_dec(v_ite_2034_);
lean_dec(v_gate_2033_);
lean_dec(v_const_2031_);
lean_dec(v_literal_2030_);
v_a_2040_ = lean_ctor_get(v_t_2029_, 0);
lean_inc_ref(v_a_2040_);
lean_dec_ref_known(v_t_2029_, 1);
v___x_2041_ = lean_apply_1(v_not_2032_, v_a_2040_);
return v___x_2041_;
}
case 3:
{
uint8_t v_a_2042_; lean_object* v_a_2043_; lean_object* v_a_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; 
lean_dec(v_ite_2034_);
lean_dec(v_not_2032_);
lean_dec(v_const_2031_);
lean_dec(v_literal_2030_);
v_a_2042_ = lean_ctor_get_uint8(v_t_2029_, sizeof(void*)*2 + 8);
v_a_2043_ = lean_ctor_get(v_t_2029_, 0);
lean_inc_ref(v_a_2043_);
v_a_2044_ = lean_ctor_get(v_t_2029_, 1);
lean_inc_ref(v_a_2044_);
lean_dec_ref_known(v_t_2029_, 2);
v___x_2045_ = lean_box(v_a_2042_);
v___x_2046_ = lean_apply_3(v_gate_2033_, v___x_2045_, v_a_2043_, v_a_2044_);
return v___x_2046_;
}
case 4:
{
lean_object* v_a_2047_; lean_object* v_a_2048_; lean_object* v_a_2049_; lean_object* v___x_2050_; 
lean_dec(v_gate_2033_);
lean_dec(v_not_2032_);
lean_dec(v_const_2031_);
lean_dec(v_literal_2030_);
v_a_2047_ = lean_ctor_get(v_t_2029_, 0);
lean_inc_ref(v_a_2047_);
v_a_2048_ = lean_ctor_get(v_t_2029_, 1);
lean_inc_ref(v_a_2048_);
v_a_2049_ = lean_ctor_get(v_t_2029_, 2);
lean_inc_ref(v_a_2049_);
lean_dec_ref_known(v_t_2029_, 3);
v___x_2050_ = lean_apply_3(v_ite_2034_, v_a_2047_, v_a_2048_, v_a_2049_);
return v___x_2050_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_casesOn___override(lean_object* v_motive_2051_, lean_object* v_t_2052_, lean_object* v_literal_2053_, lean_object* v_const_2054_, lean_object* v_not_2055_, lean_object* v_gate_2056_, lean_object* v_ite_2057_){
_start:
{
switch(lean_ptr_tag(v_t_2052_))
{
case 0:
{
lean_object* v_a_2058_; lean_object* v___x_2059_; 
lean_dec(v_ite_2057_);
lean_dec(v_gate_2056_);
lean_dec(v_not_2055_);
lean_dec(v_const_2054_);
v_a_2058_ = lean_ctor_get(v_t_2052_, 0);
lean_inc_ref(v_a_2058_);
lean_dec_ref_known(v_t_2052_, 1);
v___x_2059_ = lean_apply_1(v_literal_2053_, v_a_2058_);
return v___x_2059_;
}
case 1:
{
uint8_t v_a_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; 
lean_dec(v_ite_2057_);
lean_dec(v_gate_2056_);
lean_dec(v_not_2055_);
lean_dec(v_literal_2053_);
v_a_2060_ = lean_ctor_get_uint8(v_t_2052_, 8);
lean_dec_ref_known(v_t_2052_, 0);
v___x_2061_ = lean_box(v_a_2060_);
v___x_2062_ = lean_apply_1(v_const_2054_, v___x_2061_);
return v___x_2062_;
}
case 2:
{
lean_object* v_a_2063_; lean_object* v___x_2064_; 
lean_dec(v_ite_2057_);
lean_dec(v_gate_2056_);
lean_dec(v_const_2054_);
lean_dec(v_literal_2053_);
v_a_2063_ = lean_ctor_get(v_t_2052_, 0);
lean_inc_ref(v_a_2063_);
lean_dec_ref_known(v_t_2052_, 1);
v___x_2064_ = lean_apply_1(v_not_2055_, v_a_2063_);
return v___x_2064_;
}
case 3:
{
uint8_t v_a_2065_; lean_object* v_a_2066_; lean_object* v_a_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; 
lean_dec(v_ite_2057_);
lean_dec(v_not_2055_);
lean_dec(v_const_2054_);
lean_dec(v_literal_2053_);
v_a_2065_ = lean_ctor_get_uint8(v_t_2052_, sizeof(void*)*2 + 8);
v_a_2066_ = lean_ctor_get(v_t_2052_, 0);
lean_inc_ref(v_a_2066_);
v_a_2067_ = lean_ctor_get(v_t_2052_, 1);
lean_inc_ref(v_a_2067_);
lean_dec_ref_known(v_t_2052_, 2);
v___x_2068_ = lean_box(v_a_2065_);
v___x_2069_ = lean_apply_3(v_gate_2056_, v___x_2068_, v_a_2066_, v_a_2067_);
return v___x_2069_;
}
case 4:
{
lean_object* v_a_2070_; lean_object* v_a_2071_; lean_object* v_a_2072_; lean_object* v___x_2073_; 
lean_dec(v_gate_2056_);
lean_dec(v_not_2055_);
lean_dec(v_const_2054_);
lean_dec(v_literal_2053_);
v_a_2070_ = lean_ctor_get(v_t_2052_, 0);
lean_inc_ref(v_a_2070_);
v_a_2071_ = lean_ctor_get(v_t_2052_, 1);
lean_inc_ref(v_a_2071_);
v_a_2072_ = lean_ctor_get(v_t_2052_, 2);
lean_inc_ref(v_a_2072_);
lean_dec_ref_known(v_t_2052_, 3);
v___x_2073_ = lean_apply_3(v_ite_2057_, v_a_2070_, v_a_2071_, v_a_2072_);
return v___x_2073_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_literal___override(lean_object* v_a_2074_){
_start:
{
uint64_t v___x_2075_; uint64_t v___x_2076_; uint64_t v___x_2077_; lean_object* v___x_2078_; 
v___x_2075_ = 5ULL;
v___x_2076_ = l_Std_Tactic_BVDecide_instHashableBVPred_hash(v_a_2074_);
v___x_2077_ = lean_uint64_mix_hash(v___x_2075_, v___x_2076_);
v___x_2078_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2078_, 0, v_a_2074_);
lean_ctor_set_uint64(v___x_2078_, sizeof(void*)*1, v___x_2077_);
return v___x_2078_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(uint8_t v_a_2079_){
_start:
{
uint64_t v___x_2080_; uint64_t v___y_2082_; 
v___x_2080_ = 7ULL;
if (v_a_2079_ == 0)
{
uint64_t v___x_2085_; 
v___x_2085_ = 13ULL;
v___y_2082_ = v___x_2085_;
goto v___jp_2081_;
}
else
{
uint64_t v___x_2086_; 
v___x_2086_ = 11ULL;
v___y_2082_ = v___x_2086_;
goto v___jp_2081_;
}
v___jp_2081_:
{
uint64_t v___x_2083_; lean_object* v___x_2084_; 
v___x_2083_ = lean_uint64_mix_hash(v___x_2080_, v___y_2082_);
v___x_2084_ = lean_alloc_ctor(1, 0, 9);
lean_ctor_set_uint64(v___x_2084_, 0, v___x_2083_);
lean_ctor_set_uint8(v___x_2084_, 8, v_a_2079_);
return v___x_2084_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_const___override___boxed(lean_object* v_a_2087_){
_start:
{
uint8_t v_a_179__boxed_2088_; lean_object* v_res_2089_; 
v_a_179__boxed_2088_ = lean_unbox(v_a_2087_);
v_res_2089_ = l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(v_a_179__boxed_2088_);
return v_res_2089_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_not___override(lean_object* v_a_2090_){
_start:
{
uint64_t v___x_2091_; uint64_t v___y_2093_; 
v___x_2091_ = 11ULL;
switch(lean_ptr_tag(v_a_2090_))
{
case 1:
{
uint64_t v_hashCode_2096_; 
v_hashCode_2096_ = lean_ctor_get_uint64(v_a_2090_, 0);
v___y_2093_ = v_hashCode_2096_;
goto v___jp_2092_;
}
case 3:
{
uint64_t v_hashCode_2097_; 
v_hashCode_2097_ = lean_ctor_get_uint64(v_a_2090_, sizeof(void*)*2);
v___y_2093_ = v_hashCode_2097_;
goto v___jp_2092_;
}
case 4:
{
uint64_t v_hashCode_2098_; 
v_hashCode_2098_ = lean_ctor_get_uint64(v_a_2090_, sizeof(void*)*3);
v___y_2093_ = v_hashCode_2098_;
goto v___jp_2092_;
}
default: 
{
uint64_t v_hashCode_2099_; 
v_hashCode_2099_ = lean_ctor_get_uint64(v_a_2090_, sizeof(void*)*1);
v___y_2093_ = v_hashCode_2099_;
goto v___jp_2092_;
}
}
v___jp_2092_:
{
uint64_t v___x_2094_; lean_object* v___x_2095_; 
v___x_2094_ = lean_uint64_mix_hash(v___x_2091_, v___y_2093_);
v___x_2095_ = lean_alloc_ctor(2, 1, 8);
lean_ctor_set(v___x_2095_, 0, v_a_2090_);
lean_ctor_set_uint64(v___x_2095_, sizeof(void*)*1, v___x_2094_);
return v___x_2095_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(uint8_t v_a_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_){
_start:
{
uint64_t v___x_2103_; uint64_t v___x_2104_; uint64_t v___y_2106_; uint64_t v___y_2107_; uint64_t v___y_2113_; 
v___x_2103_ = 13ULL;
v___x_2104_ = l_Std_Tactic_BVDecide_instHashableGate_hash(v_a_2100_);
switch(lean_ptr_tag(v_a_2101_))
{
case 1:
{
uint64_t v_hashCode_2118_; 
v_hashCode_2118_ = lean_ctor_get_uint64(v_a_2101_, 0);
v___y_2113_ = v_hashCode_2118_;
goto v___jp_2112_;
}
case 3:
{
uint64_t v_hashCode_2119_; 
v_hashCode_2119_ = lean_ctor_get_uint64(v_a_2101_, sizeof(void*)*2);
v___y_2113_ = v_hashCode_2119_;
goto v___jp_2112_;
}
case 4:
{
uint64_t v_hashCode_2120_; 
v_hashCode_2120_ = lean_ctor_get_uint64(v_a_2101_, sizeof(void*)*3);
v___y_2113_ = v_hashCode_2120_;
goto v___jp_2112_;
}
default: 
{
uint64_t v_hashCode_2121_; 
v_hashCode_2121_ = lean_ctor_get_uint64(v_a_2101_, sizeof(void*)*1);
v___y_2113_ = v_hashCode_2121_;
goto v___jp_2112_;
}
}
v___jp_2105_:
{
uint64_t v___x_2108_; uint64_t v___x_2109_; uint64_t v___x_2110_; lean_object* v___x_2111_; 
v___x_2108_ = lean_uint64_mix_hash(v___y_2106_, v___y_2107_);
v___x_2109_ = lean_uint64_mix_hash(v___x_2104_, v___x_2108_);
v___x_2110_ = lean_uint64_mix_hash(v___x_2103_, v___x_2109_);
v___x_2111_ = lean_alloc_ctor(3, 2, 9);
lean_ctor_set(v___x_2111_, 0, v_a_2101_);
lean_ctor_set(v___x_2111_, 1, v_a_2102_);
lean_ctor_set_uint64(v___x_2111_, sizeof(void*)*2, v___x_2110_);
lean_ctor_set_uint8(v___x_2111_, sizeof(void*)*2 + 8, v_a_2100_);
return v___x_2111_;
}
v___jp_2112_:
{
switch(lean_ptr_tag(v_a_2102_))
{
case 1:
{
uint64_t v_hashCode_2114_; 
v_hashCode_2114_ = lean_ctor_get_uint64(v_a_2102_, 0);
v___y_2106_ = v___y_2113_;
v___y_2107_ = v_hashCode_2114_;
goto v___jp_2105_;
}
case 3:
{
uint64_t v_hashCode_2115_; 
v_hashCode_2115_ = lean_ctor_get_uint64(v_a_2102_, sizeof(void*)*2);
v___y_2106_ = v___y_2113_;
v___y_2107_ = v_hashCode_2115_;
goto v___jp_2105_;
}
case 4:
{
uint64_t v_hashCode_2116_; 
v_hashCode_2116_ = lean_ctor_get_uint64(v_a_2102_, sizeof(void*)*3);
v___y_2106_ = v___y_2113_;
v___y_2107_ = v_hashCode_2116_;
goto v___jp_2105_;
}
default: 
{
uint64_t v_hashCode_2117_; 
v_hashCode_2117_ = lean_ctor_get_uint64(v_a_2102_, sizeof(void*)*1);
v___y_2106_ = v___y_2113_;
v___y_2107_ = v_hashCode_2117_;
goto v___jp_2105_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override___boxed(lean_object* v_a_2122_, lean_object* v_a_2123_, lean_object* v_a_2124_){
_start:
{
uint8_t v_a_217__boxed_2125_; lean_object* v_res_2126_; 
v_a_217__boxed_2125_ = lean_unbox(v_a_2122_);
v_res_2126_ = l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(v_a_217__boxed_2125_, v_a_2123_, v_a_2124_);
return v_res_2126_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_ite___override(lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_){
_start:
{
uint64_t v___x_2130_; uint64_t v___y_2132_; uint64_t v___y_2133_; uint64_t v___y_2134_; uint64_t v___y_2140_; uint64_t v___y_2141_; uint64_t v___y_2147_; 
v___x_2130_ = 17ULL;
switch(lean_ptr_tag(v_a_2127_))
{
case 1:
{
uint64_t v_hashCode_2152_; 
v_hashCode_2152_ = lean_ctor_get_uint64(v_a_2127_, 0);
v___y_2147_ = v_hashCode_2152_;
goto v___jp_2146_;
}
case 3:
{
uint64_t v_hashCode_2153_; 
v_hashCode_2153_ = lean_ctor_get_uint64(v_a_2127_, sizeof(void*)*2);
v___y_2147_ = v_hashCode_2153_;
goto v___jp_2146_;
}
case 4:
{
uint64_t v_hashCode_2154_; 
v_hashCode_2154_ = lean_ctor_get_uint64(v_a_2127_, sizeof(void*)*3);
v___y_2147_ = v_hashCode_2154_;
goto v___jp_2146_;
}
default: 
{
uint64_t v_hashCode_2155_; 
v_hashCode_2155_ = lean_ctor_get_uint64(v_a_2127_, sizeof(void*)*1);
v___y_2147_ = v_hashCode_2155_;
goto v___jp_2146_;
}
}
v___jp_2131_:
{
uint64_t v___x_2135_; uint64_t v___x_2136_; uint64_t v___x_2137_; lean_object* v___x_2138_; 
v___x_2135_ = lean_uint64_mix_hash(v___y_2133_, v___y_2134_);
v___x_2136_ = lean_uint64_mix_hash(v___y_2132_, v___x_2135_);
v___x_2137_ = lean_uint64_mix_hash(v___x_2130_, v___x_2136_);
v___x_2138_ = lean_alloc_ctor(4, 3, 8);
lean_ctor_set(v___x_2138_, 0, v_a_2127_);
lean_ctor_set(v___x_2138_, 1, v_a_2128_);
lean_ctor_set(v___x_2138_, 2, v_a_2129_);
lean_ctor_set_uint64(v___x_2138_, sizeof(void*)*3, v___x_2137_);
return v___x_2138_;
}
v___jp_2139_:
{
switch(lean_ptr_tag(v_a_2129_))
{
case 1:
{
uint64_t v_hashCode_2142_; 
v_hashCode_2142_ = lean_ctor_get_uint64(v_a_2129_, 0);
v___y_2132_ = v___y_2140_;
v___y_2133_ = v___y_2141_;
v___y_2134_ = v_hashCode_2142_;
goto v___jp_2131_;
}
case 3:
{
uint64_t v_hashCode_2143_; 
v_hashCode_2143_ = lean_ctor_get_uint64(v_a_2129_, sizeof(void*)*2);
v___y_2132_ = v___y_2140_;
v___y_2133_ = v___y_2141_;
v___y_2134_ = v_hashCode_2143_;
goto v___jp_2131_;
}
case 4:
{
uint64_t v_hashCode_2144_; 
v_hashCode_2144_ = lean_ctor_get_uint64(v_a_2129_, sizeof(void*)*3);
v___y_2132_ = v___y_2140_;
v___y_2133_ = v___y_2141_;
v___y_2134_ = v_hashCode_2144_;
goto v___jp_2131_;
}
default: 
{
uint64_t v_hashCode_2145_; 
v_hashCode_2145_ = lean_ctor_get_uint64(v_a_2129_, sizeof(void*)*1);
v___y_2132_ = v___y_2140_;
v___y_2133_ = v___y_2141_;
v___y_2134_ = v_hashCode_2145_;
goto v___jp_2131_;
}
}
}
v___jp_2146_:
{
switch(lean_ptr_tag(v_a_2128_))
{
case 1:
{
uint64_t v_hashCode_2148_; 
v_hashCode_2148_ = lean_ctor_get_uint64(v_a_2128_, 0);
v___y_2140_ = v___y_2147_;
v___y_2141_ = v_hashCode_2148_;
goto v___jp_2139_;
}
case 3:
{
uint64_t v_hashCode_2149_; 
v_hashCode_2149_ = lean_ctor_get_uint64(v_a_2128_, sizeof(void*)*2);
v___y_2140_ = v___y_2147_;
v___y_2141_ = v_hashCode_2149_;
goto v___jp_2139_;
}
case 4:
{
uint64_t v_hashCode_2150_; 
v_hashCode_2150_ = lean_ctor_get_uint64(v_a_2128_, sizeof(void*)*3);
v___y_2140_ = v___y_2147_;
v___y_2141_ = v_hashCode_2150_;
goto v___jp_2139_;
}
default: 
{
uint64_t v_hashCode_2151_; 
v_hashCode_2151_ = lean_ctor_get_uint64(v_a_2128_, sizeof(void*)*1);
v___y_2140_ = v___y_2147_;
v___y_2141_ = v_hashCode_2151_;
goto v___jp_2139_;
}
}
}
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVLogicalExpr_hashCode___override(lean_object* v_x_2156_){
_start:
{
switch(lean_ptr_tag(v_x_2156_))
{
case 1:
{
uint64_t v_hashCode_2157_; 
v_hashCode_2157_ = lean_ctor_get_uint64(v_x_2156_, 0);
return v_hashCode_2157_;
}
case 3:
{
uint64_t v_hashCode_2158_; 
v_hashCode_2158_ = lean_ctor_get_uint64(v_x_2156_, sizeof(void*)*2);
return v_hashCode_2158_;
}
case 4:
{
uint64_t v_hashCode_2159_; 
v_hashCode_2159_ = lean_ctor_get_uint64(v_x_2156_, sizeof(void*)*3);
return v_hashCode_2159_;
}
default: 
{
uint64_t v_hashCode_2160_; 
v_hashCode_2160_ = lean_ctor_get_uint64(v_x_2156_, sizeof(void*)*1);
return v_hashCode_2160_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_hashCode___override___boxed(lean_object* v_x_2161_){
_start:
{
uint64_t v_res_2162_; lean_object* v_r_2163_; 
v_res_2162_ = l_Std_Tactic_BVDecide_BVLogicalExpr_hashCode___override(v_x_2161_);
lean_dec_ref(v_x_2161_);
v_r_2163_ = lean_box_uint64(v_res_2162_);
return v_r_2163_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0(void){
_start:
{
uint8_t v___x_2164_; lean_object* v___x_2165_; 
v___x_2164_ = 0;
v___x_2165_ = l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(v___x_2164_);
return v___x_2165_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default(void){
_start:
{
lean_object* v___x_2166_; 
v___x_2166_ = lean_obj_once(&l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0, &l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0_once, _init_l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0);
return v___x_2166_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr(void){
_start:
{
lean_object* v___x_2167_; 
v___x_2167_ = l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default;
return v___x_2167_;
}
}
LEAN_EXPORT uint64_t l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___lam__0(lean_object* v_expr_2168_){
_start:
{
switch(lean_ptr_tag(v_expr_2168_))
{
case 1:
{
uint64_t v_hashCode_2169_; 
v_hashCode_2169_ = lean_ctor_get_uint64(v_expr_2168_, 0);
return v_hashCode_2169_;
}
case 3:
{
uint64_t v_hashCode_2170_; 
v_hashCode_2170_ = lean_ctor_get_uint64(v_expr_2168_, sizeof(void*)*2);
return v_hashCode_2170_;
}
case 4:
{
uint64_t v_hashCode_2171_; 
v_hashCode_2171_ = lean_ctor_get_uint64(v_expr_2168_, sizeof(void*)*3);
return v_hashCode_2171_;
}
default: 
{
uint64_t v_hashCode_2172_; 
v_hashCode_2172_ = lean_ctor_get_uint64(v_expr_2168_, sizeof(void*)*1);
return v_hashCode_2172_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___lam__0___boxed(lean_object* v_expr_2173_){
_start:
{
uint64_t v_res_2174_; lean_object* v_r_2175_; 
v_res_2174_ = l_Std_Tactic_BVDecide_BVLogicalExpr_instHashable___lam__0(v_expr_2173_);
lean_dec_ref(v_expr_2173_);
v_r_2175_ = lean_box_uint64(v_res_2174_);
return v_r_2175_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe___redArg(lean_object* v_a_2178_, lean_object* v_b_2179_, lean_object* v_k_2180_){
_start:
{
size_t v___x_2181_; size_t v___x_2182_; uint8_t v___x_2183_; 
v___x_2181_ = lean_ptr_addr(v_a_2178_);
v___x_2182_ = lean_ptr_addr(v_b_2179_);
v___x_2183_ = lean_usize_dec_eq(v___x_2181_, v___x_2182_);
if (v___x_2183_ == 0)
{
lean_object* v___x_2184_; lean_object* v___x_2185_; uint8_t v___x_2186_; 
v___x_2184_ = lean_box(0);
v___x_2185_ = lean_apply_1(v_k_2180_, v___x_2184_);
v___x_2186_ = lean_unbox(v___x_2185_);
return v___x_2186_;
}
else
{
lean_dec_ref(v_k_2180_);
return v___x_2183_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe___redArg___boxed(lean_object* v_a_2187_, lean_object* v_b_2188_, lean_object* v_k_2189_){
_start:
{
uint8_t v_res_2190_; lean_object* v_r_2191_; 
v_res_2190_ = l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe___redArg(v_a_2187_, v_b_2188_, v_k_2189_);
lean_dec_ref(v_b_2188_);
lean_dec_ref(v_a_2187_);
v_r_2191_ = lean_box(v_res_2190_);
return v_r_2191_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe(lean_object* v_a_2192_, lean_object* v_b_2193_, lean_object* v_k_2194_, lean_object* v_h_2195_){
_start:
{
size_t v___x_2196_; size_t v___x_2197_; uint8_t v___x_2198_; 
v___x_2196_ = lean_ptr_addr(v_a_2192_);
v___x_2197_ = lean_ptr_addr(v_b_2193_);
v___x_2198_ = lean_usize_dec_eq(v___x_2196_, v___x_2197_);
if (v___x_2198_ == 0)
{
lean_object* v___x_2199_; lean_object* v___x_2200_; uint8_t v___x_2201_; 
v___x_2199_ = lean_box(0);
v___x_2200_ = lean_apply_1(v_k_2194_, v___x_2199_);
v___x_2201_ = lean_unbox(v___x_2200_);
return v___x_2201_;
}
else
{
lean_dec_ref(v_k_2194_);
return v___x_2198_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe___boxed(lean_object* v_a_2202_, lean_object* v_b_2203_, lean_object* v_k_2204_, lean_object* v_h_2205_){
_start:
{
uint8_t v_res_2206_; lean_object* v_r_2207_; 
v_res_2206_ = l___private_Std_Tactic_BVDecide_Bitblast_BVExpr_Basic_0__Std_Tactic_BVDecide_BVLogicalExpr_withPtrEqUnsafe(v_a_2202_, v_b_2203_, v_k_2204_, v_h_2205_);
lean_dec_ref(v_b_2203_);
lean_dec_ref(v_a_2202_);
v_r_2207_ = lean_box(v_res_2206_);
return v_r_2207_;
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(lean_object* v_l_2208_, lean_object* v_r_2209_){
_start:
{
size_t v___x_2210_; size_t v___x_2211_; uint8_t v___x_2212_; uint64_t v___y_2214_; uint64_t v___y_2215_; uint64_t v___y_2249_; 
v___x_2210_ = lean_ptr_addr(v_l_2208_);
v___x_2211_ = lean_ptr_addr(v_r_2209_);
v___x_2212_ = lean_usize_dec_eq(v___x_2210_, v___x_2211_);
if (v___x_2212_ == 0)
{
switch(lean_ptr_tag(v_l_2208_))
{
case 1:
{
uint64_t v_hashCode_2254_; 
v_hashCode_2254_ = lean_ctor_get_uint64(v_l_2208_, 0);
v___y_2249_ = v_hashCode_2254_;
goto v___jp_2248_;
}
case 3:
{
uint64_t v_hashCode_2255_; 
v_hashCode_2255_ = lean_ctor_get_uint64(v_l_2208_, sizeof(void*)*2);
v___y_2249_ = v_hashCode_2255_;
goto v___jp_2248_;
}
case 4:
{
uint64_t v_hashCode_2256_; 
v_hashCode_2256_ = lean_ctor_get_uint64(v_l_2208_, sizeof(void*)*3);
v___y_2249_ = v_hashCode_2256_;
goto v___jp_2248_;
}
default: 
{
uint64_t v_hashCode_2257_; 
v_hashCode_2257_ = lean_ctor_get_uint64(v_l_2208_, sizeof(void*)*1);
v___y_2249_ = v_hashCode_2257_;
goto v___jp_2248_;
}
}
}
else
{
return v___x_2212_;
}
v___jp_2213_:
{
uint8_t v___x_2216_; 
v___x_2216_ = lean_uint64_dec_eq(v___y_2214_, v___y_2215_);
if (v___x_2216_ == 0)
{
return v___x_2212_;
}
else
{
switch(lean_ptr_tag(v_l_2208_))
{
case 0:
{
if (lean_ptr_tag(v_r_2209_) == 0)
{
lean_object* v_a_2217_; lean_object* v_a_2218_; uint8_t v___x_2219_; 
v_a_2217_ = lean_ctor_get(v_l_2208_, 0);
v_a_2218_ = lean_ctor_get(v_r_2209_, 0);
v___x_2219_ = l_Std_Tactic_BVDecide_instDecidableEqBVPred_decEq(v_a_2217_, v_a_2218_);
return v___x_2219_;
}
else
{
return v___x_2212_;
}
}
case 1:
{
if (lean_ptr_tag(v_r_2209_) == 1)
{
uint8_t v_a_2220_; 
v_a_2220_ = lean_ctor_get_uint8(v_r_2209_, 8);
if (v_a_2220_ == 0)
{
uint8_t v_a_2221_; 
v_a_2221_ = lean_ctor_get_uint8(v_l_2208_, 8);
if (v_a_2221_ == 0)
{
return v___x_2216_;
}
else
{
return v_a_2220_;
}
}
else
{
uint8_t v_a_2222_; 
v_a_2222_ = lean_ctor_get_uint8(v_l_2208_, 8);
return v_a_2222_;
}
}
else
{
return v___x_2212_;
}
}
case 2:
{
if (lean_ptr_tag(v_r_2209_) == 2)
{
lean_object* v_a_2223_; lean_object* v_a_2224_; uint8_t v_decide_2225_; 
v_a_2223_ = lean_ctor_get(v_l_2208_, 0);
v_a_2224_ = lean_ctor_get(v_r_2209_, 0);
v_decide_2225_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_a_2223_, v_a_2224_);
if (v_decide_2225_ == 0)
{
return v___x_2212_;
}
else
{
return v_decide_2225_;
}
}
else
{
return v___x_2212_;
}
}
case 3:
{
if (lean_ptr_tag(v_r_2209_) == 3)
{
uint8_t v_a_2226_; lean_object* v_a_2227_; lean_object* v_a_2228_; uint8_t v_a_2229_; lean_object* v_a_2230_; lean_object* v_a_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; uint8_t v___x_2236_; 
v_a_2226_ = lean_ctor_get_uint8(v_l_2208_, sizeof(void*)*2 + 8);
v_a_2227_ = lean_ctor_get(v_l_2208_, 0);
v_a_2228_ = lean_ctor_get(v_l_2208_, 1);
v_a_2229_ = lean_ctor_get_uint8(v_r_2209_, sizeof(void*)*2 + 8);
v_a_2230_ = lean_ctor_get(v_r_2209_, 0);
v_a_2231_ = lean_ctor_get(v_r_2209_, 1);
v___x_2232_ = lean_box(v_a_2226_);
v___x_2233_ = lean_obj_tag_nat(v___x_2232_);
lean_dec(v___x_2232_);
v___x_2234_ = lean_box(v_a_2229_);
v___x_2235_ = lean_obj_tag_nat(v___x_2234_);
lean_dec(v___x_2234_);
v___x_2236_ = lean_nat_dec_eq(v___x_2233_, v___x_2235_);
if (v___x_2236_ == 0)
{
return v___x_2236_;
}
else
{
uint8_t v_decide_2237_; 
v_decide_2237_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_a_2227_, v_a_2230_);
if (v_decide_2237_ == 0)
{
return v___x_2212_;
}
else
{
uint8_t v_decide_2238_; 
v_decide_2238_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_a_2228_, v_a_2231_);
if (v_decide_2238_ == 0)
{
return v___x_2212_;
}
else
{
return v___x_2236_;
}
}
}
}
else
{
return v___x_2212_;
}
}
case 4:
{
if (lean_ptr_tag(v_r_2209_) == 4)
{
lean_object* v_a_2239_; lean_object* v_a_2240_; lean_object* v_a_2241_; lean_object* v_a_2242_; lean_object* v_a_2243_; lean_object* v_a_2244_; uint8_t v_decide_2245_; 
v_a_2239_ = lean_ctor_get(v_l_2208_, 0);
v_a_2240_ = lean_ctor_get(v_l_2208_, 1);
v_a_2241_ = lean_ctor_get(v_l_2208_, 2);
v_a_2242_ = lean_ctor_get(v_r_2209_, 0);
v_a_2243_ = lean_ctor_get(v_r_2209_, 1);
v_a_2244_ = lean_ctor_get(v_r_2209_, 2);
v_decide_2245_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_a_2239_, v_a_2242_);
if (v_decide_2245_ == 0)
{
return v___x_2212_;
}
else
{
uint8_t v_decide_2246_; 
v_decide_2246_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_a_2240_, v_a_2243_);
if (v_decide_2246_ == 0)
{
return v___x_2212_;
}
else
{
uint8_t v_decide_2247_; 
v_decide_2247_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_a_2241_, v_a_2244_);
if (v_decide_2247_ == 0)
{
return v___x_2212_;
}
else
{
return v_decide_2247_;
}
}
}
}
else
{
return v___x_2212_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
v___jp_2248_:
{
switch(lean_ptr_tag(v_r_2209_))
{
case 1:
{
uint64_t v_hashCode_2250_; 
v_hashCode_2250_ = lean_ctor_get_uint64(v_r_2209_, 0);
v___y_2214_ = v___y_2249_;
v___y_2215_ = v_hashCode_2250_;
goto v___jp_2213_;
}
case 3:
{
uint64_t v_hashCode_2251_; 
v_hashCode_2251_ = lean_ctor_get_uint64(v_r_2209_, sizeof(void*)*2);
v___y_2214_ = v___y_2249_;
v___y_2215_ = v_hashCode_2251_;
goto v___jp_2213_;
}
case 4:
{
uint64_t v_hashCode_2252_; 
v_hashCode_2252_ = lean_ctor_get_uint64(v_r_2209_, sizeof(void*)*3);
v___y_2214_ = v___y_2249_;
v___y_2215_ = v_hashCode_2252_;
goto v___jp_2213_;
}
default: 
{
uint64_t v_hashCode_2253_; 
v_hashCode_2253_ = lean_ctor_get_uint64(v_r_2209_, sizeof(void*)*1);
v___y_2214_ = v___y_2249_;
v___y_2215_ = v_hashCode_2253_;
goto v___jp_2213_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_decEq___boxed(lean_object* v_l_2258_, lean_object* v_r_2259_){
_start:
{
uint8_t v_res_2260_; lean_object* v_r_2261_; 
v_res_2260_ = l_Std_Tactic_BVDecide_BVLogicalExpr_decEq(v_l_2258_, v_r_2259_);
lean_dec_ref(v_r_2259_);
lean_dec_ref(v_l_2258_);
v_r_2261_ = lean_box(v_res_2260_);
return v_r_2261_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_toString(lean_object* v_x_2266_){
_start:
{
switch(lean_ptr_tag(v_x_2266_))
{
case 0:
{
lean_object* v_a_2267_; lean_object* v___x_2268_; 
v_a_2267_ = lean_ctor_get(v_x_2266_, 0);
lean_inc_ref(v_a_2267_);
lean_dec_ref_known(v_x_2266_, 1);
v___x_2268_ = l_Std_Tactic_BVDecide_BVPred_toString(v_a_2267_);
return v___x_2268_;
}
case 1:
{
uint8_t v_a_2269_; 
v_a_2269_ = lean_ctor_get_uint8(v_x_2266_, 8);
lean_dec_ref_known(v_x_2266_, 0);
if (v_a_2269_ == 0)
{
lean_object* v___x_2270_; 
v___x_2270_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__0));
return v___x_2270_;
}
else
{
lean_object* v___x_2271_; 
v___x_2271_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__1));
return v___x_2271_;
}
}
case 2:
{
lean_object* v_a_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; 
v_a_2272_ = lean_ctor_get(v_x_2266_, 0);
lean_inc_ref(v_a_2272_);
lean_dec_ref_known(v_x_2266_, 1);
v___x_2273_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__2));
v___x_2274_ = l_Std_Tactic_BVDecide_BVLogicalExpr_toString(v_a_2272_);
v___x_2275_ = lean_string_append(v___x_2273_, v___x_2274_);
lean_dec_ref(v___x_2274_);
return v___x_2275_;
}
case 3:
{
uint8_t v_a_2276_; lean_object* v_a_2277_; lean_object* v_a_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; lean_object* v___x_2290_; 
v_a_2276_ = lean_ctor_get_uint8(v_x_2266_, sizeof(void*)*2 + 8);
v_a_2277_ = lean_ctor_get(v_x_2266_, 0);
lean_inc_ref(v_a_2277_);
v_a_2278_ = lean_ctor_get(v_x_2266_, 1);
lean_inc_ref(v_a_2278_);
lean_dec_ref_known(v_x_2266_, 2);
v___x_2279_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__1));
v___x_2280_ = l_Std_Tactic_BVDecide_BVLogicalExpr_toString(v_a_2277_);
v___x_2281_ = lean_string_append(v___x_2279_, v___x_2280_);
lean_dec_ref(v___x_2280_);
v___x_2282_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__2));
v___x_2283_ = lean_string_append(v___x_2281_, v___x_2282_);
v___x_2284_ = l_Std_Tactic_BVDecide_Gate_toString(v_a_2276_);
v___x_2285_ = lean_string_append(v___x_2283_, v___x_2284_);
lean_dec_ref(v___x_2284_);
v___x_2286_ = lean_string_append(v___x_2285_, v___x_2282_);
v___x_2287_ = l_Std_Tactic_BVDecide_BVLogicalExpr_toString(v_a_2278_);
v___x_2288_ = lean_string_append(v___x_2286_, v___x_2287_);
lean_dec_ref(v___x_2287_);
v___x_2289_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_2290_ = lean_string_append(v___x_2288_, v___x_2289_);
return v___x_2290_;
}
case 4:
{
lean_object* v_a_2291_; lean_object* v_a_2292_; lean_object* v_a_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; 
v_a_2291_ = lean_ctor_get(v_x_2266_, 0);
lean_inc_ref(v_a_2291_);
v_a_2292_ = lean_ctor_get(v_x_2266_, 1);
lean_inc_ref(v_a_2292_);
v_a_2293_ = lean_ctor_get(v_x_2266_, 2);
lean_inc_ref(v_a_2293_);
lean_dec_ref_known(v_x_2266_, 3);
v___x_2294_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVLogicalExpr_toString___closed__3));
v___x_2295_ = l_Std_Tactic_BVDecide_BVLogicalExpr_toString(v_a_2291_);
v___x_2296_ = lean_string_append(v___x_2294_, v___x_2295_);
lean_dec_ref(v___x_2295_);
v___x_2297_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__2));
v___x_2298_ = lean_string_append(v___x_2296_, v___x_2297_);
v___x_2299_ = l_Std_Tactic_BVDecide_BVLogicalExpr_toString(v_a_2292_);
v___x_2300_ = lean_string_append(v___x_2298_, v___x_2299_);
lean_dec_ref(v___x_2299_);
v___x_2301_ = lean_string_append(v___x_2300_, v___x_2297_);
v___x_2302_ = l_Std_Tactic_BVDecide_BVLogicalExpr_toString(v_a_2293_);
v___x_2303_ = lean_string_append(v___x_2301_, v___x_2302_);
lean_dec_ref(v___x_2302_);
v___x_2304_ = ((lean_object*)(l_Std_Tactic_BVDecide_BVExpr_toString___closed__3));
v___x_2305_ = lean_string_append(v___x_2303_, v___x_2304_);
return v___x_2305_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT uint8_t l_Std_Tactic_BVDecide_BVLogicalExpr_eval(lean_object* v_assign_2308_, lean_object* v_x_2309_){
_start:
{
switch(lean_ptr_tag(v_x_2309_))
{
case 0:
{
lean_object* v_a_2310_; uint8_t v___x_2311_; 
v_a_2310_ = lean_ctor_get(v_x_2309_, 0);
lean_inc_ref(v_a_2310_);
lean_dec_ref_known(v_x_2309_, 1);
v___x_2311_ = l_Std_Tactic_BVDecide_BVPred_eval(v_assign_2308_, v_a_2310_);
return v___x_2311_;
}
case 1:
{
uint8_t v_a_2312_; 
v_a_2312_ = lean_ctor_get_uint8(v_x_2309_, 8);
lean_dec_ref_known(v_x_2309_, 0);
return v_a_2312_;
}
case 2:
{
lean_object* v_a_2313_; uint8_t v___x_2314_; 
v_a_2313_ = lean_ctor_get(v_x_2309_, 0);
lean_inc_ref(v_a_2313_);
lean_dec_ref_known(v_x_2309_, 1);
v___x_2314_ = l_Std_Tactic_BVDecide_BVLogicalExpr_eval(v_assign_2308_, v_a_2313_);
if (v___x_2314_ == 0)
{
uint8_t v___x_2315_; 
v___x_2315_ = 1;
return v___x_2315_;
}
else
{
uint8_t v___x_2316_; 
v___x_2316_ = 0;
return v___x_2316_;
}
}
case 3:
{
uint8_t v_a_2317_; lean_object* v_a_2318_; lean_object* v_a_2319_; uint8_t v___x_2320_; uint8_t v___x_2321_; uint8_t v___x_2322_; 
v_a_2317_ = lean_ctor_get_uint8(v_x_2309_, sizeof(void*)*2 + 8);
v_a_2318_ = lean_ctor_get(v_x_2309_, 0);
lean_inc_ref(v_a_2318_);
v_a_2319_ = lean_ctor_get(v_x_2309_, 1);
lean_inc_ref(v_a_2319_);
lean_dec_ref_known(v_x_2309_, 2);
v___x_2320_ = l_Std_Tactic_BVDecide_BVLogicalExpr_eval(v_assign_2308_, v_a_2318_);
v___x_2321_ = l_Std_Tactic_BVDecide_BVLogicalExpr_eval(v_assign_2308_, v_a_2319_);
v___x_2322_ = l_Std_Tactic_BVDecide_Gate_eval(v_a_2317_, v___x_2320_, v___x_2321_);
return v___x_2322_;
}
case 4:
{
lean_object* v_a_2323_; lean_object* v_a_2324_; lean_object* v_a_2325_; uint8_t v___x_2326_; 
v_a_2323_ = lean_ctor_get(v_x_2309_, 0);
lean_inc_ref(v_a_2323_);
v_a_2324_ = lean_ctor_get(v_x_2309_, 1);
lean_inc_ref(v_a_2324_);
v_a_2325_ = lean_ctor_get(v_x_2309_, 2);
lean_inc_ref(v_a_2325_);
lean_dec_ref_known(v_x_2309_, 3);
v___x_2326_ = l_Std_Tactic_BVDecide_BVLogicalExpr_eval(v_assign_2308_, v_a_2323_);
if (v___x_2326_ == 0)
{
lean_dec_ref(v_a_2324_);
v_x_2309_ = v_a_2325_;
goto _start;
}
else
{
lean_dec_ref(v_a_2325_);
v_x_2309_ = v_a_2324_;
goto _start;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_eval___boxed(lean_object* v_assign_2329_, lean_object* v_x_2330_){
_start:
{
uint8_t v_res_2331_; lean_object* v_r_2332_; 
v_res_2331_ = l_Std_Tactic_BVDecide_BVLogicalExpr_eval(v_assign_2329_, v_x_2330_);
lean_dec_ref(v_assign_2329_);
v_r_2332_ = lean_box(v_res_2331_);
return v_r_2332_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_BVLogicalExpr_false(void){
_start:
{
lean_object* v___x_2333_; 
v___x_2333_ = lean_obj_once(&l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0, &l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0_once, _init_l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default___closed__0);
return v___x_2333_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_BVLogicalExpr_true___closed__0(void){
_start:
{
uint8_t v___x_2334_; lean_object* v___x_2335_; 
v___x_2334_ = 1;
v___x_2335_ = l_Std_Tactic_BVDecide_BVLogicalExpr_const___override(v___x_2334_);
return v___x_2335_;
}
}
static lean_object* _init_l_Std_Tactic_BVDecide_BVLogicalExpr_true(void){
_start:
{
lean_object* v___x_2336_; 
v___x_2336_ = lean_obj_once(&l_Std_Tactic_BVDecide_BVLogicalExpr_true___closed__0, &l_Std_Tactic_BVDecide_BVLogicalExpr_true___closed__0_once, _init_l_Std_Tactic_BVDecide_BVLogicalExpr_true___closed__0);
return v___x_2336_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_and(lean_object* v_lhs_2337_, lean_object* v_rhs_2338_){
_start:
{
uint8_t v___x_2339_; lean_object* v___x_2340_; 
v___x_2339_ = 0;
v___x_2340_ = l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(v___x_2339_, v_lhs_2337_, v_rhs_2338_);
return v___x_2340_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_xor(lean_object* v_lhs_2341_, lean_object* v_rhs_2342_){
_start:
{
uint8_t v___x_2343_; lean_object* v___x_2344_; 
v___x_2343_ = 1;
v___x_2344_ = l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(v___x_2343_, v_lhs_2341_, v_rhs_2342_);
return v___x_2344_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_beq(lean_object* v_lhs_2345_, lean_object* v_rhs_2346_){
_start:
{
uint8_t v___x_2347_; lean_object* v___x_2348_; 
v___x_2347_ = 2;
v___x_2348_ = l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(v___x_2347_, v_lhs_2345_, v_rhs_2346_);
return v___x_2348_;
}
}
LEAN_EXPORT lean_object* l_Std_Tactic_BVDecide_BVLogicalExpr_or(lean_object* v_lhs_2349_, lean_object* v_rhs_2350_){
_start:
{
uint8_t v___x_2351_; lean_object* v___x_2352_; 
v___x_2351_ = 3;
v___x_2352_ = l_Std_Tactic_BVDecide_BVLogicalExpr_gate___override(v___x_2351_, v_lhs_2349_, v_rhs_2350_);
return v___x_2352_;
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
