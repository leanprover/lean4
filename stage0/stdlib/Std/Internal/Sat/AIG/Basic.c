// Lean compiler output
// Module: Std.Internal.Sat.AIG.Basic
// Imports: public import Std.Data.HashSet public import Init.Data.Vector.Basic public import Init.Data.Hashable public import Init.Data.String.Defs public import Init.Data.ToString.Macro import Init.Omega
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_UInt64_ofNat___boxed(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_instDecidableEqFin___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_land(lean_object*, lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Bool_toNat(uint8_t);
lean_object* lean_nat_lxor(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_lor(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesIdent(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Internal_Sat_AIG_instHashableFanin_hash(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instHashableFanin_hash___boxed(lean_object*);
static const lean_closure_object l_Std_Internal_Sat_AIG_instHashableFanin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_Sat_AIG_instHashableFanin_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_instHashableFanin___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_instHashableFanin___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Internal_Sat_AIG_instHashableFanin = (const lean_object*)&l_Std_Internal_Sat_AIG_instHashableFanin___closed__0_value;
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Internal_Sat_AIG_instReprFanin_repr_spec__0(lean_object*);
static const lean_string_object l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__0_value;
static const lean_string_object l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "val"};
static const lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__1 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__1_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__1_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__2 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__2_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__2_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__3 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__3_value;
static const lean_string_object l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__4 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__4_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__4_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__5 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__5_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__3_value),((lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__5_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__6 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__6_value;
static lean_once_cell_t l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__7;
static const lean_string_object l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__8 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__8_value;
static lean_once_cell_t l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__9;
static lean_once_cell_t l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__10;
static const lean_ctor_object l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__0_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__11 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__11_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__8_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__12 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__12_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Internal_Sat_AIG_instReprFanin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_Sat_AIG_instReprFanin_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_instReprFanin___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Internal_Sat_AIG_instReprFanin = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprFanin___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_instDecidableEqFanin_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instDecidableEqFanin_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_instDecidableEqFanin(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instDecidableEqFanin___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instInhabitedFanin_default;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instInhabitedFanin;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Fanin_mk(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Fanin_mk___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Fanin_gate(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Fanin_gate___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_Fanin_invert(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Fanin_invert___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Fanin_flip(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Fanin_flip___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_false_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_false_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_atom_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_atom_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_gate_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_gate_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Internal_Sat_AIG_instHashableDecl_hash___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instHashableDecl_hash___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Internal_Sat_AIG_instHashableDecl_hash(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instHashableDecl_hash___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instHashableDecl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instHashableDecl(lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Std.Internal.Sat.AIG.Decl.false"};
static const lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__0_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__0_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__1 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__1_value;
static lean_once_cell_t l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__2;
static lean_once_cell_t l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__3;
static const lean_string_object l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Std.Internal.Sat.AIG.Decl.atom"};
static const lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__4 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__4_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__4_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__5 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__5_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__5_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__6 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__6_value;
static const lean_string_object l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Std.Internal.Sat.AIG.Decl.gate"};
static const lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__7 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__7_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__7_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__8 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__8_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__8_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__9 = (const lean_object*)&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprDecl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprDecl(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_instDecidableEqDecl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instDecidableEqDecl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_instDecidableEqDecl(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instDecidableEqDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instInhabitedDecl_default___redArg();
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instInhabitedDecl_default___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instInhabitedDecl_default(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instInhabitedDecl___redArg();
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instInhabitedDecl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instInhabitedDecl(lean_object*);
static const lean_string_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value;
static const lean_string_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value;
static const lean_string_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__2 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__2_value;
static const lean_string_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__3 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__3_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__4_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__4_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__4_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__4 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__4_value;
static const lean_array_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__5 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__5_value;
static const lean_string_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__6 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__6_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__7_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__7_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__7_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__7 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__7_value;
static const lean_string_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__8 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__8_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__9 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__9_value;
static const lean_string_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__10 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__10_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__11_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__11_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__11_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(50, 13, 241, 145, 67, 153, 105, 177)}};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__11 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__11_value;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__12;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__13;
static const lean_string_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__14 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__14_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__15_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__15_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__15_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__15 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__15_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__9_value),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__5_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__16 = (const lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__16_value;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__17;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__18;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__19;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__20;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__21;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__22;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__23;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__24;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__25;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__26;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__27;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__28;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__29;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__30;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_empty___auto__1;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__0;
static lean_once_cell_t l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_empty___redArg();
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_empty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_empty(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_empty___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_Cache_insert___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_insert___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_insert___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_insert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_insert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_get_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_get_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_get_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_Basic_0__Std_Internal_Sat_AIG_Cache_ofAtoms_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_Basic_0__Std_Internal_Sat_AIG_Cache_ofAtoms_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Std_Internal_Sat_AIG_empty___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Internal_Sat_AIG_empty___redArg___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_empty___redArg___closed__0_value;
static lean_once_cell_t l_Std_Internal_Sat_AIG_empty___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_empty___redArg___closed__1;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty___redArg();
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty___redArg___boxed(lean_object*);
static lean_once_cell_t l_Std_Internal_Sat_AIG_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_empty___closed__0;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instMembership___redArg();
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instMembership___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instMembership(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instMembership___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_cast___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_cast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_cast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_flip___redArg(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_flip___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_flip(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_flip___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_not___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_not(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_not___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_cast___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_cast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_cast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_invert___redArg(lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_invert___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_invert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_invert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_TernaryInput_cast___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_TernaryInput_cast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_TernaryInput_cast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = " [color=blue]"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle___closed__0_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = " [color=red]"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle___closed__1 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle___closed__1_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle(uint8_t);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle___boxed(lean_object*);
static const lean_closure_object l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_UInt64_ofNat___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__0_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " -> "};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__1 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__1_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "; "};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__2 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__2_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ";"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__3 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__3_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_Basic_0__Std_Internal_Sat_AIG_toGraphviz_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_Basic_0__Std_Internal_Sat_AIG_toGraphviz_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " [label=\""};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__0_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__1 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__1_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "\", shape=box];"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__2 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__2_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "\", shape=doublecircle];"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__3 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__3_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 21, .m_data = " ∧\",shape=trapezium];"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__4 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__4_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__0_value;
static lean_once_cell_t l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__1;
static lean_once_cell_t l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__2;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Digraph AIG {"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__3 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__3_value;
static const lean_string_object l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "}"};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__4 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__4_value;
static const lean_closure_object l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__5 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__5_value;
static const lean_closure_object l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__6 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__6_value;
static const lean_closure_object l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__7 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__7_value;
static const lean_closure_object l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__8 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__8_value;
static const lean_closure_object l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__9 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__9_value;
static const lean_closure_object l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__10 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__10_value;
static const lean_closure_object l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__11 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__11_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__5_value),((lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__6_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__12 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__12_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__12_value),((lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__7_value),((lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__8_value),((lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__9_value),((lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__10_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__13 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__13_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__13_value),((lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__11_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__14 = (const lean_object*)&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__14_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_denote_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_denote_go___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_denote_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_denote_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_denote___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_denote___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_denote(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_denote___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__0_value;
static const lean_string_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Internal"};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__1 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__1_value;
static const lean_string_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Sat"};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__2 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__2_value;
static const lean_string_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "AIG"};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__3 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__3_value;
static const lean_string_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 9, .m_data = "term⟦_,_⟧"};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__4 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__4_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__1_value),LEAN_SCALAR_PTR_LITERAL(225, 148, 172, 135, 227, 248, 47, 24)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__2_value),LEAN_SCALAR_PTR_LITERAL(134, 83, 5, 231, 227, 168, 124, 84)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__3_value),LEAN_SCALAR_PTR_LITERAL(102, 208, 173, 190, 196, 161, 76, 101)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5_value_aux_3),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__4_value),LEAN_SCALAR_PTR_LITERAL(81, 87, 7, 109, 128, 60, 20, 114)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5_value;
static const lean_string_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__6 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__6_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__6_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__7 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__7_value;
static const lean_string_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟦"};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__9 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__9_value;
static const lean_string_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__10 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__10_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__10_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__11 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__11_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__12 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__12_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__7_value),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__9_value),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__12_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__13 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__13_value;
static const lean_string_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__14 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__14_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__14_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__15 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__15_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__7_value),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__13_value),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__15_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__16 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__16_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__7_value),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__16_value),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__12_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__17 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__17_value;
static const lean_string_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟧"};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__19 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__19_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__7_value),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__17_value),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__19_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__20 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__20_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__20_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__21 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__21_value;
LEAN_EXPORT const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__21_value;
static const lean_string_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 11, .m_data = "term⟦_,_,_⟧"};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__0_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__1_value),LEAN_SCALAR_PTR_LITERAL(225, 148, 172, 135, 227, 248, 47, 24)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__2_value),LEAN_SCALAR_PTR_LITERAL(134, 83, 5, 231, 227, 168, 124, 84)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__3_value),LEAN_SCALAR_PTR_LITERAL(102, 208, 173, 190, 196, 161, 76, 101)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1_value_aux_3),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__0_value),LEAN_SCALAR_PTR_LITERAL(222, 165, 230, 118, 234, 172, 239, 43)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__7_value),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__17_value),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__15_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__2 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__2_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__7_value),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__2_value),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__12_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__3 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__3_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__7_value),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__3_value),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__19_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__4 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__4_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__4_value)}};
static const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__5 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__5_value;
LEAN_EXPORT const lean_object* l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7 = (const lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__5_value;
static const lean_string_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__0_value;
static const lean_string_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__1 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__1_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2_value;
static const lean_string_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "denote"};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__3 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__3_value;
static lean_once_cell_t l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(104, 157, 36, 77, 177, 136, 111, 163)}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__5 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__5_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__6_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__1_value),LEAN_SCALAR_PTR_LITERAL(225, 148, 172, 135, 227, 248, 47, 24)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__6_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__2_value),LEAN_SCALAR_PTR_LITERAL(134, 83, 5, 231, 227, 168, 124, 84)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__6_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__6_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__3_value),LEAN_SCALAR_PTR_LITERAL(102, 208, 173, 190, 196, 161, 76, 101)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__6_value_aux_3),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(57, 16, 230, 239, 203, 197, 64, 206)}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__6 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__6_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__6_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__7 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__7_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__6_value)}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__8 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__8_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__9 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__9_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__7_value),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__9_value)}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__10 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__10_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "paren"};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__0_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__1_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__1_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__1_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(124, 9, 161, 194, 227, 100, 20, 110)}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__1 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__1_value;
static const lean_string_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__2 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__2_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__3_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__3_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__3_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__3 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__3_value;
static const lean_string_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__4 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__4_value;
static const lean_string_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__5 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__5_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__6 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__6_value;
static lean_once_cell_t l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__7;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__8_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__1_value),LEAN_SCALAR_PTR_LITERAL(225, 148, 172, 135, 227, 248, 47, 24)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__8_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__2_value),LEAN_SCALAR_PTR_LITERAL(134, 83, 5, 231, 227, 168, 124, 84)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__8_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__3_value),LEAN_SCALAR_PTR_LITERAL(102, 208, 173, 190, 196, 161, 76, 101)}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__8 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__8_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__8_value)}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__9 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__9_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__10 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__10_value;
static const lean_string_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Entrypoint.mk"};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__11 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__11_value;
static lean_once_cell_t l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__12;
static const lean_string_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Entrypoint"};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__13 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__13_value;
static const lean_string_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__14 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__14_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__13_value),LEAN_SCALAR_PTR_LITERAL(32, 62, 221, 40, 56, 94, 198, 41)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__15_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(152, 61, 134, 182, 121, 216, 110, 135)}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__15 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__15_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__1_value),LEAN_SCALAR_PTR_LITERAL(225, 148, 172, 135, 227, 248, 47, 24)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__2_value),LEAN_SCALAR_PTR_LITERAL(134, 83, 5, 231, 227, 168, 124, 84)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__3_value),LEAN_SCALAR_PTR_LITERAL(102, 208, 173, 190, 196, 161, 76, 101)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16_value_aux_3),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__13_value),LEAN_SCALAR_PTR_LITERAL(193, 20, 109, 208, 200, 167, 3, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16_value_aux_4),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(77, 150, 12, 47, 192, 203, 105, 138)}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__17 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__17_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__16_value)}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__18 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__18_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__18_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__19 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__19_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__17_value),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__19_value)}};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__20 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__20_value;
static const lean_string_object l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__21 = (const lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__21_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "structInst"};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__0_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__1_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__1_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__1_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__0_value),LEAN_SCALAR_PTR_LITERAL(50, 43, 73, 62, 118, 124, 31, 28)}};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__1 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__1_value;
static const lean_string_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__2 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__2_value;
static const lean_string_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "structInstFields"};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__3 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__3_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__4_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__4_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__4_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__3_value),LEAN_SCALAR_PTR_LITERAL(0, 82, 141, 43, 62, 171, 163, 69)}};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__4 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__4_value;
static const lean_string_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "structInstField"};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__5 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__5_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__6_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__6_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__6_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__5_value),LEAN_SCALAR_PTR_LITERAL(50, 77, 20, 88, 28, 210, 230, 84)}};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__6 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__6_value;
static const lean_string_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "structInstLVal"};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__7 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__7_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__8_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__8_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__8_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__7_value),LEAN_SCALAR_PTR_LITERAL(185, 133, 6, 147, 6, 183, 100, 198)}};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__8 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__8_value;
static const lean_string_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "aig"};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__9 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__9_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__9_value),LEAN_SCALAR_PTR_LITERAL(115, 31, 37, 57, 248, 230, 152, 117)}};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__10 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__10_value;
static const lean_string_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "structInstFieldDef"};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__11 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__11_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__12_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__12_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__12_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__11_value),LEAN_SCALAR_PTR_LITERAL(81, 102, 39, 227, 176, 252, 65, 103)}};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__12 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__12_value;
static const lean_string_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "start"};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__13 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__13_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__13_value),LEAN_SCALAR_PTR_LITERAL(169, 129, 58, 248, 205, 160, 234, 176)}};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__14 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__14_value;
static const lean_string_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inv"};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__15 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__15_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__15_value),LEAN_SCALAR_PTR_LITERAL(238, 17, 139, 80, 143, 212, 32, 86)}};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__16 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__16_value;
static const lean_string_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "optEllipsis"};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__17 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__17_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__18_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__18_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__18_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__17_value),LEAN_SCALAR_PTR_LITERAL(13, 1, 242, 203, 207, 188, 181, 160)}};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__18 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__18_value;
static const lean_string_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "anonymousCtor"};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__19 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__19_value;
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__20_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__20_value_aux_0),((lean_object*)&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__20_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__20_value_aux_1),((lean_object*)&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__20_value_aux_2),((lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__19_value),LEAN_SCALAR_PTR_LITERAL(56, 53, 154, 97, 179, 232, 94, 186)}};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__20 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__20_value;
static const lean_string_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟨"};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__21 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__21_value;
static const lean_string_object l_Std_Internal_Sat_AIG_unexpandDenote___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟩"};
static const lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___closed__22 = (const lean_object*)&l_Std_Internal_Sat_AIG_unexpandDenote___closed__22_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_unexpandDenote(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_isConstant___redArg(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_isConstant___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_isConstant(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_isConstant___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Std_Internal_Sat_AIG_instHashableFanin_hash(lean_object* v_t_1_){
_start:
{
uint64_t v___x_2_; 
v___x_2_ = lean_uint64_of_nat(v_t_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instHashableFanin_hash___boxed(lean_object* v_t_3_){
_start:
{
uint64_t v_res_4_; lean_object* v_r_5_; 
v_res_4_ = l_Std_Internal_Sat_AIG_instHashableFanin_hash(v_t_3_);
lean_dec(v_t_3_);
v_r_5_ = lean_box_uint64(v_res_4_);
return v_r_5_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Std_Internal_Sat_AIG_instReprFanin_repr_spec__0(lean_object* v_a_8_){
_start:
{
lean_object* v___x_9_; 
v___x_9_ = lean_nat_to_int(v_a_8_);
return v___x_9_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_23_; lean_object* v___x_24_; 
v___x_23_ = lean_unsigned_to_nat(7u);
v___x_24_ = lean_nat_to_int(v___x_23_);
return v___x_24_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_26_ = ((lean_object*)(l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__0));
v___x_27_ = lean_string_length(v___x_26_);
return v___x_27_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_28_ = lean_obj_once(&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__9, &l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__9_once, _init_l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__9);
v___x_29_ = lean_nat_to_int(v___x_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg(lean_object* v_x_34_){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; uint8_t v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_35_ = ((lean_object*)(l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__6));
v___x_36_ = lean_obj_once(&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__7, &l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__7_once, _init_l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__7);
v___x_37_ = l_Nat_reprFast(v_x_34_);
v___x_38_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_38_, 0, v___x_37_);
v___x_39_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_39_, 0, v___x_36_);
lean_ctor_set(v___x_39_, 1, v___x_38_);
v___x_40_ = 0;
v___x_41_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_41_, 0, v___x_39_);
lean_ctor_set_uint8(v___x_41_, sizeof(void*)*1, v___x_40_);
v___x_42_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_42_, 0, v___x_35_);
lean_ctor_set(v___x_42_, 1, v___x_41_);
v___x_43_ = lean_obj_once(&l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__10, &l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__10_once, _init_l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__10);
v___x_44_ = ((lean_object*)(l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__11));
v___x_45_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_45_, 0, v___x_44_);
lean_ctor_set(v___x_45_, 1, v___x_42_);
v___x_46_ = ((lean_object*)(l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___closed__12));
v___x_47_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_47_, 0, v___x_45_);
lean_ctor_set(v___x_47_, 1, v___x_46_);
v___x_48_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_48_, 0, v___x_43_);
lean_ctor_set(v___x_48_, 1, v___x_47_);
v___x_49_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_49_, 0, v___x_48_);
lean_ctor_set_uint8(v___x_49_, sizeof(void*)*1, v___x_40_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg___boxed(lean_object* v_x_50_){
_start:
{
lean_object* v_res_51_; 
v_res_51_ = l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg(v_x_50_);
lean_dec(v_x_50_);
return v_res_51_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr(lean_object* v_x_52_, lean_object* v_prec_53_){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg(v_x_52_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprFanin_repr___boxed(lean_object* v_x_55_, lean_object* v_prec_56_){
_start:
{
lean_object* v_res_57_; 
v_res_57_ = l_Std_Internal_Sat_AIG_instReprFanin_repr(v_x_55_, v_prec_56_);
lean_dec(v_prec_56_);
lean_dec(v_x_55_);
return v_res_57_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_instDecidableEqFanin_decEq(lean_object* v_x_60_, lean_object* v_x_61_){
_start:
{
uint8_t v___x_62_; 
v___x_62_ = lean_nat_dec_eq(v_x_60_, v_x_61_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instDecidableEqFanin_decEq___boxed(lean_object* v_x_63_, lean_object* v_x_64_){
_start:
{
uint8_t v_res_65_; lean_object* v_r_66_; 
v_res_65_ = l_Std_Internal_Sat_AIG_instDecidableEqFanin_decEq(v_x_63_, v_x_64_);
lean_dec(v_x_64_);
lean_dec(v_x_63_);
v_r_66_ = lean_box(v_res_65_);
return v_r_66_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_instDecidableEqFanin(lean_object* v_x_67_, lean_object* v_x_68_){
_start:
{
uint8_t v___x_69_; 
v___x_69_ = lean_nat_dec_eq(v_x_67_, v_x_68_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instDecidableEqFanin___boxed(lean_object* v_x_70_, lean_object* v_x_71_){
_start:
{
uint8_t v_res_72_; lean_object* v_r_73_; 
v_res_72_ = l_Std_Internal_Sat_AIG_instDecidableEqFanin(v_x_70_, v_x_71_);
lean_dec(v_x_71_);
lean_dec(v_x_70_);
v_r_73_ = lean_box(v_res_72_);
return v_r_73_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_instInhabitedFanin_default(void){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = lean_unsigned_to_nat(0u);
return v___x_74_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_instInhabitedFanin(void){
_start:
{
lean_object* v___x_75_; 
v___x_75_ = lean_unsigned_to_nat(0u);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Fanin_mk(lean_object* v_gate_76_, uint8_t v_invert_77_){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_78_ = lean_unsigned_to_nat(2u);
v___x_79_ = lean_nat_mul(v_gate_76_, v___x_78_);
v___x_80_ = l_Bool_toNat(v_invert_77_);
v___x_81_ = lean_nat_lor(v___x_79_, v___x_80_);
lean_dec(v___x_80_);
lean_dec(v___x_79_);
return v___x_81_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Fanin_mk___boxed(lean_object* v_gate_82_, lean_object* v_invert_83_){
_start:
{
uint8_t v_invert_boxed_84_; lean_object* v_res_85_; 
v_invert_boxed_84_ = lean_unbox(v_invert_83_);
v_res_85_ = l_Std_Internal_Sat_AIG_Fanin_mk(v_gate_82_, v_invert_boxed_84_);
lean_dec(v_gate_82_);
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Fanin_gate(lean_object* v_f_86_){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_87_ = lean_unsigned_to_nat(1u);
v___x_88_ = lean_nat_shiftr(v_f_86_, v___x_87_);
return v___x_88_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Fanin_gate___boxed(lean_object* v_f_89_){
_start:
{
lean_object* v_res_90_; 
v_res_90_ = l_Std_Internal_Sat_AIG_Fanin_gate(v_f_89_);
lean_dec(v_f_89_);
return v_res_90_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_Fanin_invert(lean_object* v_f_91_){
_start:
{
lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; uint8_t v___x_95_; 
v___x_92_ = lean_unsigned_to_nat(1u);
v___x_93_ = lean_nat_land(v___x_92_, v_f_91_);
v___x_94_ = lean_unsigned_to_nat(0u);
v___x_95_ = lean_nat_dec_eq(v___x_93_, v___x_94_);
lean_dec(v___x_93_);
if (v___x_95_ == 0)
{
uint8_t v___x_96_; 
v___x_96_ = 1;
return v___x_96_;
}
else
{
uint8_t v___x_97_; 
v___x_97_ = 0;
return v___x_97_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Fanin_invert___boxed(lean_object* v_f_98_){
_start:
{
uint8_t v_res_99_; lean_object* v_r_100_; 
v_res_99_ = l_Std_Internal_Sat_AIG_Fanin_invert(v_f_98_);
lean_dec(v_f_98_);
v_r_100_ = lean_box(v_res_99_);
return v_r_100_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Fanin_flip(lean_object* v_f_101_, uint8_t v_val_102_){
_start:
{
lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_103_ = l_Bool_toNat(v_val_102_);
v___x_104_ = lean_nat_lxor(v_f_101_, v___x_103_);
lean_dec(v___x_103_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Fanin_flip___boxed(lean_object* v_f_105_, lean_object* v_val_106_){
_start:
{
uint8_t v_val_boxed_107_; lean_object* v_res_108_; 
v_val_boxed_107_ = lean_unbox(v_val_106_);
v_res_108_ = l_Std_Internal_Sat_AIG_Fanin_flip(v_f_105_, v_val_boxed_107_);
lean_dec(v_f_105_);
return v_res_108_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_ctorIdx___impl___redArg(lean_object* v_x_109_){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = lean_obj_tag_nat(v_x_109_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_ctorIdx___impl___redArg___boxed(lean_object* v_x_111_){
_start:
{
lean_object* v_res_112_; 
v_res_112_ = l_Std_Internal_Sat_AIG_Decl_ctorIdx___impl___redArg(v_x_111_);
lean_dec(v_x_111_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_ctorIdx___impl(lean_object* v_00_u03b1_113_, lean_object* v_x_114_){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = lean_obj_tag_nat(v_x_114_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_ctorIdx___impl___boxed(lean_object* v_00_u03b1_116_, lean_object* v_x_117_){
_start:
{
lean_object* v_res_118_; 
v_res_118_ = l_Std_Internal_Sat_AIG_Decl_ctorIdx___impl(v_00_u03b1_116_, v_x_117_);
lean_dec(v_x_117_);
return v_res_118_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_ctorElim___redArg(lean_object* v_t_119_, lean_object* v_k_120_){
_start:
{
switch(lean_obj_tag(v_t_119_))
{
case 0:
{
return v_k_120_;
}
case 1:
{
lean_object* v_idx_121_; lean_object* v___x_122_; 
v_idx_121_ = lean_ctor_get(v_t_119_, 0);
lean_inc(v_idx_121_);
lean_dec_ref_known(v_t_119_, 1);
v___x_122_ = lean_apply_1(v_k_120_, v_idx_121_);
return v___x_122_;
}
default: 
{
lean_object* v_l_123_; lean_object* v_r_124_; lean_object* v___x_125_; 
v_l_123_ = lean_ctor_get(v_t_119_, 0);
lean_inc(v_l_123_);
v_r_124_ = lean_ctor_get(v_t_119_, 1);
lean_inc(v_r_124_);
lean_dec_ref_known(v_t_119_, 2);
v___x_125_ = lean_apply_2(v_k_120_, v_l_123_, v_r_124_);
return v___x_125_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_ctorElim(lean_object* v_00_u03b1_126_, lean_object* v_motive_127_, lean_object* v_ctorIdx_128_, lean_object* v_t_129_, lean_object* v_h_130_, lean_object* v_k_131_){
_start:
{
lean_object* v___x_132_; 
v___x_132_ = l_Std_Internal_Sat_AIG_Decl_ctorElim___redArg(v_t_129_, v_k_131_);
return v___x_132_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_ctorElim___boxed(lean_object* v_00_u03b1_133_, lean_object* v_motive_134_, lean_object* v_ctorIdx_135_, lean_object* v_t_136_, lean_object* v_h_137_, lean_object* v_k_138_){
_start:
{
lean_object* v_res_139_; 
v_res_139_ = l_Std_Internal_Sat_AIG_Decl_ctorElim(v_00_u03b1_133_, v_motive_134_, v_ctorIdx_135_, v_t_136_, v_h_137_, v_k_138_);
lean_dec(v_ctorIdx_135_);
return v_res_139_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_false_elim___redArg(lean_object* v_t_140_, lean_object* v_false_141_){
_start:
{
lean_object* v___x_142_; 
v___x_142_ = l_Std_Internal_Sat_AIG_Decl_ctorElim___redArg(v_t_140_, v_false_141_);
return v___x_142_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_false_elim(lean_object* v_00_u03b1_143_, lean_object* v_motive_144_, lean_object* v_t_145_, lean_object* v_h_146_, lean_object* v_false_147_){
_start:
{
lean_object* v___x_148_; 
v___x_148_ = l_Std_Internal_Sat_AIG_Decl_ctorElim___redArg(v_t_145_, v_false_147_);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_atom_elim___redArg(lean_object* v_t_149_, lean_object* v_atom_150_){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = l_Std_Internal_Sat_AIG_Decl_ctorElim___redArg(v_t_149_, v_atom_150_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_atom_elim(lean_object* v_00_u03b1_152_, lean_object* v_motive_153_, lean_object* v_t_154_, lean_object* v_h_155_, lean_object* v_atom_156_){
_start:
{
lean_object* v___x_157_; 
v___x_157_ = l_Std_Internal_Sat_AIG_Decl_ctorElim___redArg(v_t_154_, v_atom_156_);
return v___x_157_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_gate_elim___redArg(lean_object* v_t_158_, lean_object* v_gate_159_){
_start:
{
lean_object* v___x_160_; 
v___x_160_ = l_Std_Internal_Sat_AIG_Decl_ctorElim___redArg(v_t_158_, v_gate_159_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Decl_gate_elim(lean_object* v_00_u03b1_161_, lean_object* v_motive_162_, lean_object* v_t_163_, lean_object* v_h_164_, lean_object* v_gate_165_){
_start:
{
lean_object* v___x_166_; 
v___x_166_ = l_Std_Internal_Sat_AIG_Decl_ctorElim___redArg(v_t_163_, v_gate_165_);
return v___x_166_;
}
}
LEAN_EXPORT uint64_t l_Std_Internal_Sat_AIG_instHashableDecl_hash___redArg(lean_object* v_x_167_, lean_object* v_t_168_){
_start:
{
switch(lean_obj_tag(v_t_168_))
{
case 0:
{
uint64_t v___x_169_; 
lean_dec_ref(v_x_167_);
v___x_169_ = 0ULL;
return v___x_169_;
}
case 1:
{
lean_object* v_idx_170_; uint64_t v___x_171_; lean_object* v___x_172_; uint64_t v___x_173_; uint64_t v___x_174_; 
v_idx_170_ = lean_ctor_get(v_t_168_, 0);
lean_inc(v_idx_170_);
lean_dec_ref_known(v_t_168_, 1);
v___x_171_ = 1ULL;
v___x_172_ = lean_apply_1(v_x_167_, v_idx_170_);
v___x_173_ = lean_unbox_uint64(v___x_172_);
lean_dec_ref(v___x_172_);
v___x_174_ = lean_uint64_mix_hash(v___x_171_, v___x_173_);
return v___x_174_;
}
default: 
{
lean_object* v_l_175_; lean_object* v_r_176_; uint64_t v___x_177_; uint64_t v___x_178_; uint64_t v___x_179_; uint64_t v___x_180_; uint64_t v___x_181_; 
lean_dec_ref(v_x_167_);
v_l_175_ = lean_ctor_get(v_t_168_, 0);
lean_inc(v_l_175_);
v_r_176_ = lean_ctor_get(v_t_168_, 1);
lean_inc(v_r_176_);
lean_dec_ref_known(v_t_168_, 2);
v___x_177_ = 2ULL;
v___x_178_ = lean_uint64_of_nat(v_l_175_);
lean_dec(v_l_175_);
v___x_179_ = lean_uint64_mix_hash(v___x_177_, v___x_178_);
v___x_180_ = lean_uint64_of_nat(v_r_176_);
lean_dec(v_r_176_);
v___x_181_ = lean_uint64_mix_hash(v___x_179_, v___x_180_);
return v___x_181_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instHashableDecl_hash___redArg___boxed(lean_object* v_x_182_, lean_object* v_t_183_){
_start:
{
uint64_t v_res_184_; lean_object* v_r_185_; 
v_res_184_ = l_Std_Internal_Sat_AIG_instHashableDecl_hash___redArg(v_x_182_, v_t_183_);
v_r_185_ = lean_box_uint64(v_res_184_);
return v_r_185_;
}
}
LEAN_EXPORT uint64_t l_Std_Internal_Sat_AIG_instHashableDecl_hash(lean_object* v_00_u03b1_186_, lean_object* v_x_187_, lean_object* v_t_188_){
_start:
{
uint64_t v___x_189_; 
v___x_189_ = l_Std_Internal_Sat_AIG_instHashableDecl_hash___redArg(v_x_187_, v_t_188_);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instHashableDecl_hash___boxed(lean_object* v_00_u03b1_190_, lean_object* v_x_191_, lean_object* v_t_192_){
_start:
{
uint64_t v_res_193_; lean_object* v_r_194_; 
v_res_193_ = l_Std_Internal_Sat_AIG_instHashableDecl_hash(v_00_u03b1_190_, v_x_191_, v_t_192_);
v_r_194_ = lean_box_uint64(v_res_193_);
return v_r_194_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instHashableDecl___redArg(lean_object* v_x_195_){
_start:
{
lean_object* v___x_196_; 
v___x_196_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_instHashableDecl_hash___boxed), 3, 2);
lean_closure_set(v___x_196_, 0, lean_box(0));
lean_closure_set(v___x_196_, 1, v_x_195_);
return v___x_196_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instHashableDecl(lean_object* v_00_u03b1_197_, lean_object* v_x_198_){
_start:
{
lean_object* v___x_199_; 
v___x_199_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_instHashableDecl_hash___boxed), 3, 2);
lean_closure_set(v___x_199_, 0, lean_box(0));
lean_closure_set(v___x_199_, 1, v_x_198_);
return v___x_199_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__2(void){
_start:
{
lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_203_ = lean_unsigned_to_nat(2u);
v___x_204_ = lean_nat_to_int(v___x_203_);
return v___x_204_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__3(void){
_start:
{
lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_205_ = lean_unsigned_to_nat(1u);
v___x_206_ = lean_nat_to_int(v___x_205_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg(lean_object* v_inst_219_, lean_object* v_x_220_, lean_object* v_prec_221_){
_start:
{
lean_object* v___y_223_; 
switch(lean_obj_tag(v_x_220_))
{
case 0:
{
lean_object* v___x_229_; uint8_t v___x_230_; 
lean_dec_ref(v_inst_219_);
v___x_229_ = lean_unsigned_to_nat(1024u);
v___x_230_ = lean_nat_dec_le(v___x_229_, v_prec_221_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; 
v___x_231_ = lean_obj_once(&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__2, &l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__2_once, _init_l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__2);
v___y_223_ = v___x_231_;
goto v___jp_222_;
}
else
{
lean_object* v___x_232_; 
v___x_232_ = lean_obj_once(&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__3, &l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__3_once, _init_l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__3);
v___y_223_ = v___x_232_;
goto v___jp_222_;
}
}
case 1:
{
lean_object* v_idx_233_; lean_object* v___y_235_; lean_object* v___x_244_; uint8_t v___x_245_; 
v_idx_233_ = lean_ctor_get(v_x_220_, 0);
lean_inc(v_idx_233_);
lean_dec_ref_known(v_x_220_, 1);
v___x_244_ = lean_unsigned_to_nat(1024u);
v___x_245_ = lean_nat_dec_le(v___x_244_, v_prec_221_);
if (v___x_245_ == 0)
{
lean_object* v___x_246_; 
v___x_246_ = lean_obj_once(&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__2, &l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__2_once, _init_l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__2);
v___y_235_ = v___x_246_;
goto v___jp_234_;
}
else
{
lean_object* v___x_247_; 
v___x_247_ = lean_obj_once(&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__3, &l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__3_once, _init_l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__3);
v___y_235_ = v___x_247_;
goto v___jp_234_;
}
v___jp_234_:
{
lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; uint8_t v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_236_ = ((lean_object*)(l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__6));
v___x_237_ = lean_unsigned_to_nat(1024u);
v___x_238_ = lean_apply_2(v_inst_219_, v_idx_233_, v___x_237_);
v___x_239_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_239_, 0, v___x_236_);
lean_ctor_set(v___x_239_, 1, v___x_238_);
lean_inc(v___y_235_);
v___x_240_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_240_, 0, v___y_235_);
lean_ctor_set(v___x_240_, 1, v___x_239_);
v___x_241_ = 0;
v___x_242_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_242_, 0, v___x_240_);
lean_ctor_set_uint8(v___x_242_, sizeof(void*)*1, v___x_241_);
v___x_243_ = l_Repr_addAppParen(v___x_242_, v_prec_221_);
return v___x_243_;
}
}
default: 
{
lean_object* v_l_248_; lean_object* v_r_249_; lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_272_; 
lean_dec_ref(v_inst_219_);
v_l_248_ = lean_ctor_get(v_x_220_, 0);
v_r_249_ = lean_ctor_get(v_x_220_, 1);
v_isSharedCheck_272_ = !lean_is_exclusive(v_x_220_);
if (v_isSharedCheck_272_ == 0)
{
v___x_251_ = v_x_220_;
v_isShared_252_ = v_isSharedCheck_272_;
goto v_resetjp_250_;
}
else
{
lean_inc(v_r_249_);
lean_inc(v_l_248_);
lean_dec(v_x_220_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_272_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
lean_object* v___y_254_; lean_object* v___x_268_; uint8_t v___x_269_; 
v___x_268_ = lean_unsigned_to_nat(1024u);
v___x_269_ = lean_nat_dec_le(v___x_268_, v_prec_221_);
if (v___x_269_ == 0)
{
lean_object* v___x_270_; 
v___x_270_ = lean_obj_once(&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__2, &l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__2_once, _init_l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__2);
v___y_254_ = v___x_270_;
goto v___jp_253_;
}
else
{
lean_object* v___x_271_; 
v___x_271_ = lean_obj_once(&l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__3, &l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__3_once, _init_l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__3);
v___y_254_ = v___x_271_;
goto v___jp_253_;
}
v___jp_253_:
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_259_; 
v___x_255_ = lean_box(1);
v___x_256_ = ((lean_object*)(l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__9));
v___x_257_ = l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg(v_l_248_);
lean_dec(v_l_248_);
if (v_isShared_252_ == 0)
{
lean_ctor_set_tag(v___x_251_, 5);
lean_ctor_set(v___x_251_, 1, v___x_257_);
lean_ctor_set(v___x_251_, 0, v___x_256_);
v___x_259_ = v___x_251_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v___x_256_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v___x_257_);
v___x_259_ = v_reuseFailAlloc_267_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; uint8_t v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; 
v___x_260_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_260_, 0, v___x_259_);
lean_ctor_set(v___x_260_, 1, v___x_255_);
v___x_261_ = l_Std_Internal_Sat_AIG_instReprFanin_repr___redArg(v_r_249_);
lean_dec(v_r_249_);
v___x_262_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_262_, 0, v___x_260_);
lean_ctor_set(v___x_262_, 1, v___x_261_);
lean_inc(v___y_254_);
v___x_263_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_263_, 0, v___y_254_);
lean_ctor_set(v___x_263_, 1, v___x_262_);
v___x_264_ = 0;
v___x_265_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_265_, 0, v___x_263_);
lean_ctor_set_uint8(v___x_265_, sizeof(void*)*1, v___x_264_);
v___x_266_ = l_Repr_addAppParen(v___x_265_, v_prec_221_);
return v___x_266_;
}
}
}
}
}
v___jp_222_:
{
lean_object* v___x_224_; lean_object* v___x_225_; uint8_t v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_224_ = ((lean_object*)(l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___closed__1));
lean_inc(v___y_223_);
v___x_225_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_225_, 0, v___y_223_);
lean_ctor_set(v___x_225_, 1, v___x_224_);
v___x_226_ = 0;
v___x_227_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_227_, 0, v___x_225_);
lean_ctor_set_uint8(v___x_227_, sizeof(void*)*1, v___x_226_);
v___x_228_ = l_Repr_addAppParen(v___x_227_, v_prec_221_);
return v___x_228_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg___boxed(lean_object* v_inst_273_, lean_object* v_x_274_, lean_object* v_prec_275_){
_start:
{
lean_object* v_res_276_; 
v_res_276_ = l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg(v_inst_273_, v_x_274_, v_prec_275_);
lean_dec(v_prec_275_);
return v_res_276_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr(lean_object* v_00_u03b1_277_, lean_object* v_inst_278_, lean_object* v_x_279_, lean_object* v_prec_280_){
_start:
{
lean_object* v___x_281_; 
v___x_281_ = l_Std_Internal_Sat_AIG_instReprDecl_repr___redArg(v_inst_278_, v_x_279_, v_prec_280_);
return v___x_281_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprDecl_repr___boxed(lean_object* v_00_u03b1_282_, lean_object* v_inst_283_, lean_object* v_x_284_, lean_object* v_prec_285_){
_start:
{
lean_object* v_res_286_; 
v_res_286_ = l_Std_Internal_Sat_AIG_instReprDecl_repr(v_00_u03b1_282_, v_inst_283_, v_x_284_, v_prec_285_);
lean_dec(v_prec_285_);
return v_res_286_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprDecl___redArg(lean_object* v_inst_287_){
_start:
{
lean_object* v___x_288_; 
v___x_288_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_instReprDecl_repr___boxed), 4, 2);
lean_closure_set(v___x_288_, 0, lean_box(0));
lean_closure_set(v___x_288_, 1, v_inst_287_);
return v___x_288_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instReprDecl(lean_object* v_00_u03b1_289_, lean_object* v_inst_290_){
_start:
{
lean_object* v___x_291_; 
v___x_291_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_instReprDecl_repr___boxed), 4, 2);
lean_closure_set(v___x_291_, 0, lean_box(0));
lean_closure_set(v___x_291_, 1, v_inst_290_);
return v___x_291_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg(lean_object* v_inst_292_, lean_object* v_x_293_, lean_object* v_x_294_){
_start:
{
switch(lean_obj_tag(v_x_293_))
{
case 0:
{
lean_dec_ref(v_inst_292_);
if (lean_obj_tag(v_x_294_) == 0)
{
uint8_t v___x_295_; 
v___x_295_ = 1;
return v___x_295_;
}
else
{
uint8_t v___x_296_; 
lean_dec(v_x_294_);
v___x_296_ = 0;
return v___x_296_;
}
}
case 1:
{
if (lean_obj_tag(v_x_294_) == 1)
{
lean_object* v_idx_297_; lean_object* v_idx_298_; lean_object* v___x_299_; uint8_t v___x_300_; 
v_idx_297_ = lean_ctor_get(v_x_293_, 0);
lean_inc(v_idx_297_);
lean_dec_ref_known(v_x_293_, 1);
v_idx_298_ = lean_ctor_get(v_x_294_, 0);
lean_inc(v_idx_298_);
lean_dec_ref_known(v_x_294_, 1);
v___x_299_ = lean_apply_2(v_inst_292_, v_idx_297_, v_idx_298_);
v___x_300_ = lean_unbox(v___x_299_);
return v___x_300_;
}
else
{
uint8_t v___x_301_; 
lean_dec_ref_known(v_x_293_, 1);
lean_dec(v_x_294_);
lean_dec_ref(v_inst_292_);
v___x_301_ = 0;
return v___x_301_;
}
}
default: 
{
lean_dec_ref(v_inst_292_);
if (lean_obj_tag(v_x_294_) == 2)
{
lean_object* v_l_302_; lean_object* v_r_303_; lean_object* v_l_304_; lean_object* v_r_305_; uint8_t v___x_306_; 
v_l_302_ = lean_ctor_get(v_x_293_, 0);
lean_inc(v_l_302_);
v_r_303_ = lean_ctor_get(v_x_293_, 1);
lean_inc(v_r_303_);
lean_dec_ref_known(v_x_293_, 2);
v_l_304_ = lean_ctor_get(v_x_294_, 0);
lean_inc(v_l_304_);
v_r_305_ = lean_ctor_get(v_x_294_, 1);
lean_inc(v_r_305_);
lean_dec_ref_known(v_x_294_, 2);
v___x_306_ = lean_nat_dec_eq(v_l_302_, v_l_304_);
lean_dec(v_l_304_);
lean_dec(v_l_302_);
if (v___x_306_ == 0)
{
lean_dec(v_r_305_);
lean_dec(v_r_303_);
return v___x_306_;
}
else
{
uint8_t v___x_307_; 
v___x_307_ = lean_nat_dec_eq(v_r_303_, v_r_305_);
lean_dec(v_r_305_);
lean_dec(v_r_303_);
return v___x_307_;
}
}
else
{
uint8_t v___x_308_; 
lean_dec_ref_known(v_x_293_, 2);
lean_dec(v_x_294_);
v___x_308_ = 0;
return v___x_308_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg___boxed(lean_object* v_inst_309_, lean_object* v_x_310_, lean_object* v_x_311_){
_start:
{
uint8_t v_res_312_; lean_object* v_r_313_; 
v_res_312_ = l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg(v_inst_309_, v_x_310_, v_x_311_);
v_r_313_ = lean_box(v_res_312_);
return v_r_313_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq(lean_object* v_00_u03b1_314_, lean_object* v_inst_315_, lean_object* v_x_316_, lean_object* v_x_317_){
_start:
{
uint8_t v___x_318_; 
v___x_318_ = l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg(v_inst_315_, v_x_316_, v_x_317_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___boxed(lean_object* v_00_u03b1_319_, lean_object* v_inst_320_, lean_object* v_x_321_, lean_object* v_x_322_){
_start:
{
uint8_t v_res_323_; lean_object* v_r_324_; 
v_res_323_ = l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq(v_00_u03b1_319_, v_inst_320_, v_x_321_, v_x_322_);
v_r_324_ = lean_box(v_res_323_);
return v_r_324_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_instDecidableEqDecl___redArg(lean_object* v_inst_325_, lean_object* v_x_326_, lean_object* v_x_327_){
_start:
{
uint8_t v___x_328_; 
v___x_328_ = l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg(v_inst_325_, v_x_326_, v_x_327_);
return v___x_328_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instDecidableEqDecl___redArg___boxed(lean_object* v_inst_329_, lean_object* v_x_330_, lean_object* v_x_331_){
_start:
{
uint8_t v_res_332_; lean_object* v_r_333_; 
v_res_332_ = l_Std_Internal_Sat_AIG_instDecidableEqDecl___redArg(v_inst_329_, v_x_330_, v_x_331_);
v_r_333_ = lean_box(v_res_332_);
return v_r_333_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_instDecidableEqDecl(lean_object* v_00_u03b1_334_, lean_object* v_inst_335_, lean_object* v_x_336_, lean_object* v_x_337_){
_start:
{
uint8_t v___x_338_; 
v___x_338_ = l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg(v_inst_335_, v_x_336_, v_x_337_);
return v___x_338_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instDecidableEqDecl___boxed(lean_object* v_00_u03b1_339_, lean_object* v_inst_340_, lean_object* v_x_341_, lean_object* v_x_342_){
_start:
{
uint8_t v_res_343_; lean_object* v_r_344_; 
v_res_343_ = l_Std_Internal_Sat_AIG_instDecidableEqDecl(v_00_u03b1_339_, v_inst_340_, v_x_341_, v_x_342_);
v_r_344_ = lean_box(v_res_343_);
return v_r_344_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instInhabitedDecl_default___redArg(){
_start:
{
lean_object* v___x_346_; 
v___x_346_ = lean_box(0);
return v___x_346_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instInhabitedDecl_default___redArg___boxed(lean_object* v___dummy_347_){
_start:
{
lean_object* v_res_348_; 
v_res_348_ = l_Std_Internal_Sat_AIG_instInhabitedDecl_default___redArg();
return v_res_348_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instInhabitedDecl_default(lean_object* v_00_u03b1_349_){
_start:
{
lean_object* v___x_350_; 
v___x_350_ = lean_box(0);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instInhabitedDecl___redArg(){
_start:
{
lean_object* v___x_352_; 
v___x_352_ = lean_box(0);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instInhabitedDecl___redArg___boxed(lean_object* v___dummy_353_){
_start:
{
lean_object* v_res_354_; 
v_res_354_ = l_Std_Internal_Sat_AIG_instInhabitedDecl___redArg();
return v_res_354_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instInhabitedDecl(lean_object* v_a_355_){
_start:
{
lean_object* v___x_356_; 
v___x_356_ = lean_box(0);
return v___x_356_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__12(void){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; 
v___x_383_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__10));
v___x_384_ = l_Lean_mkAtom(v___x_383_);
return v___x_384_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__13(void){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; 
v___x_385_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__12, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__12_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__12);
v___x_386_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__5));
v___x_387_ = lean_array_push(v___x_386_, v___x_385_);
return v___x_387_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__17(void){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_398_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__16));
v___x_399_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__5));
v___x_400_ = lean_array_push(v___x_399_, v___x_398_);
return v___x_400_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__18(void){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
v___x_401_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__17, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__17_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__17);
v___x_402_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__15));
v___x_403_ = lean_box(2);
v___x_404_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_404_, 0, v___x_403_);
lean_ctor_set(v___x_404_, 1, v___x_402_);
lean_ctor_set(v___x_404_, 2, v___x_401_);
return v___x_404_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__19(void){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_405_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__18, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__18_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__18);
v___x_406_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__13, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__13_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__13);
v___x_407_ = lean_array_push(v___x_406_, v___x_405_);
return v___x_407_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__20(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_408_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__16));
v___x_409_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__19, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__19_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__19);
v___x_410_ = lean_array_push(v___x_409_, v___x_408_);
return v___x_410_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__21(void){
_start:
{
lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_411_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__16));
v___x_412_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__20, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__20_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__20);
v___x_413_ = lean_array_push(v___x_412_, v___x_411_);
return v___x_413_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__22(void){
_start:
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_414_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__16));
v___x_415_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__21, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__21_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__21);
v___x_416_ = lean_array_push(v___x_415_, v___x_414_);
return v___x_416_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__23(void){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_417_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__16));
v___x_418_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__22, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__22_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__22);
v___x_419_ = lean_array_push(v___x_418_, v___x_417_);
return v___x_419_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__24(void){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_420_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__23, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__23_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__23);
v___x_421_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__11));
v___x_422_ = lean_box(2);
v___x_423_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_423_, 0, v___x_422_);
lean_ctor_set(v___x_423_, 1, v___x_421_);
lean_ctor_set(v___x_423_, 2, v___x_420_);
return v___x_423_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__25(void){
_start:
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
v___x_424_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__24, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__24_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__24);
v___x_425_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__5));
v___x_426_ = lean_array_push(v___x_425_, v___x_424_);
return v___x_426_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__26(void){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_427_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__25, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__25_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__25);
v___x_428_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__9));
v___x_429_ = lean_box(2);
v___x_430_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_430_, 0, v___x_429_);
lean_ctor_set(v___x_430_, 1, v___x_428_);
lean_ctor_set(v___x_430_, 2, v___x_427_);
return v___x_430_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__27(void){
_start:
{
lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_431_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__26, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__26_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__26);
v___x_432_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__5));
v___x_433_ = lean_array_push(v___x_432_, v___x_431_);
return v___x_433_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__28(void){
_start:
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_434_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__27, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__27_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__27);
v___x_435_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__7));
v___x_436_ = lean_box(2);
v___x_437_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_437_, 0, v___x_436_);
lean_ctor_set(v___x_437_, 1, v___x_435_);
lean_ctor_set(v___x_437_, 2, v___x_434_);
return v___x_437_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__29(void){
_start:
{
lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_438_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__28, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__28_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__28);
v___x_439_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__5));
v___x_440_ = lean_array_push(v___x_439_, v___x_438_);
return v___x_440_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__30(void){
_start:
{
lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; 
v___x_441_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__29, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__29_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__29);
v___x_442_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__4));
v___x_443_ = lean_box(2);
v___x_444_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_444_, 0, v___x_443_);
lean_ctor_set(v___x_444_, 1, v___x_442_);
lean_ctor_set(v___x_444_, 2, v___x_441_);
return v___x_444_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1(void){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__30, &l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__30_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__30);
return v___x_445_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__0(void){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_446_ = lean_box(0);
v___x_447_ = lean_unsigned_to_nat(16u);
v___x_448_ = lean_mk_array(v___x_447_, v___x_446_);
return v___x_448_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1(void){
_start:
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_449_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__0, &l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__0_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__0);
v___x_450_ = lean_unsigned_to_nat(0u);
v___x_451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_451_, 0, v___x_450_);
lean_ctor_set(v___x_451_, 1, v___x_449_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_empty___redArg(){
_start:
{
lean_object* v___x_453_; 
v___x_453_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1, &l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_empty___redArg___boxed(lean_object* v___dummy_454_){
_start:
{
lean_object* v_res_455_; 
v_res_455_ = l_Std_Internal_Sat_AIG_Cache_empty___redArg();
return v_res_455_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_empty(lean_object* v_00_u03b1_456_, lean_object* v_inst_457_, lean_object* v_inst_458_, lean_object* v_decls_459_, lean_object* v_hatoms_460_){
_start:
{
lean_object* v___x_461_; 
v___x_461_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1, &l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1);
return v___x_461_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_empty___boxed(lean_object* v_00_u03b1_462_, lean_object* v_inst_463_, lean_object* v_inst_464_, lean_object* v_decls_465_, lean_object* v_hatoms_466_){
_start:
{
lean_object* v_res_467_; 
v_res_467_ = l_Std_Internal_Sat_AIG_Cache_empty(v_00_u03b1_462_, v_inst_463_, v_inst_464_, v_decls_465_, v_hatoms_466_);
lean_dec_ref(v_decls_465_);
lean_dec_ref(v_inst_464_);
lean_dec_ref(v_inst_463_);
return v_res_467_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_Cache_insert___redArg___lam__0(lean_object* v_inst_468_, lean_object* v_a_469_, lean_object* v_b_470_){
_start:
{
uint8_t v___x_471_; 
v___x_471_ = l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg(v_inst_468_, v_a_469_, v_b_470_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_insert___redArg___lam__0___boxed(lean_object* v_inst_472_, lean_object* v_a_473_, lean_object* v_b_474_){
_start:
{
uint8_t v_res_475_; lean_object* v_r_476_; 
v_res_475_ = l_Std_Internal_Sat_AIG_Cache_insert___redArg___lam__0(v_inst_472_, v_a_473_, v_b_474_);
v_r_476_ = lean_box(v_res_475_);
return v_r_476_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_insert___redArg(lean_object* v_inst_477_, lean_object* v_inst_478_, lean_object* v_decls_479_, lean_object* v_cache_480_, lean_object* v_decl_481_){
_start:
{
lean_object* v___f_482_; lean_object* v___x_483_; lean_object* v___f_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
v___f_482_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_Cache_insert___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_482_, 0, v_inst_478_);
v___x_483_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_instHashableDecl_hash___boxed), 3, 2);
lean_closure_set(v___x_483_, 0, lean_box(0));
lean_closure_set(v___x_483_, 1, v_inst_477_);
v___f_484_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_484_, 0, v___f_482_);
v___x_485_ = lean_array_get_size(v_decls_479_);
v___x_486_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_484_, v___x_483_, v_cache_480_, v_decl_481_, v___x_485_);
return v___x_486_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_insert___redArg___boxed(lean_object* v_inst_487_, lean_object* v_inst_488_, lean_object* v_decls_489_, lean_object* v_cache_490_, lean_object* v_decl_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l_Std_Internal_Sat_AIG_Cache_insert___redArg(v_inst_487_, v_inst_488_, v_decls_489_, v_cache_490_, v_decl_491_);
lean_dec_ref(v_decls_489_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_insert(lean_object* v_00_u03b1_493_, lean_object* v_inst_494_, lean_object* v_inst_495_, lean_object* v_decls_496_, lean_object* v_cache_497_, lean_object* v_decl_498_, lean_object* v_hmiss_499_){
_start:
{
lean_object* v___f_500_; lean_object* v___x_501_; lean_object* v___f_502_; lean_object* v___x_503_; lean_object* v___x_504_; 
v___f_500_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_Cache_insert___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_500_, 0, v_inst_495_);
v___x_501_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_instHashableDecl_hash___boxed), 3, 2);
lean_closure_set(v___x_501_, 0, lean_box(0));
lean_closure_set(v___x_501_, 1, v_inst_494_);
v___f_502_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_502_, 0, v___f_500_);
v___x_503_ = lean_array_get_size(v_decls_496_);
v___x_504_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_502_, v___x_501_, v_cache_497_, v_decl_498_, v___x_503_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_insert___boxed(lean_object* v_00_u03b1_505_, lean_object* v_inst_506_, lean_object* v_inst_507_, lean_object* v_decls_508_, lean_object* v_cache_509_, lean_object* v_decl_510_, lean_object* v_hmiss_511_){
_start:
{
lean_object* v_res_512_; 
v_res_512_ = l_Std_Internal_Sat_AIG_Cache_insert(v_00_u03b1_505_, v_inst_506_, v_inst_507_, v_decls_508_, v_cache_509_, v_decl_510_, v_hmiss_511_);
lean_dec_ref(v_decls_508_);
return v_res_512_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_get_x3f___redArg(lean_object* v_inst_513_, lean_object* v_inst_514_, lean_object* v_cache_515_, lean_object* v_decl_516_){
_start:
{
lean_object* v___f_517_; lean_object* v___x_518_; lean_object* v___f_519_; lean_object* v___x_520_; 
v___f_517_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_Cache_insert___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_517_, 0, v_inst_514_);
v___x_518_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_instHashableDecl_hash___boxed), 3, 2);
lean_closure_set(v___x_518_, 0, lean_box(0));
lean_closure_set(v___x_518_, 1, v_inst_513_);
v___f_519_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_519_, 0, v___f_517_);
v___x_520_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_519_, v___x_518_, v_cache_515_, v_decl_516_);
if (lean_obj_tag(v___x_520_) == 0)
{
lean_object* v___x_521_; 
v___x_521_ = lean_box(0);
return v___x_521_;
}
else
{
lean_object* v_val_522_; lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_529_; 
v_val_522_ = lean_ctor_get(v___x_520_, 0);
v_isSharedCheck_529_ = !lean_is_exclusive(v___x_520_);
if (v_isSharedCheck_529_ == 0)
{
v___x_524_ = v___x_520_;
v_isShared_525_ = v_isSharedCheck_529_;
goto v_resetjp_523_;
}
else
{
lean_inc(v_val_522_);
lean_dec(v___x_520_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_529_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
lean_object* v___x_527_; 
if (v_isShared_525_ == 0)
{
v___x_527_ = v___x_524_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v_val_522_);
v___x_527_ = v_reuseFailAlloc_528_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
return v___x_527_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_get_x3f___redArg___boxed(lean_object* v_inst_530_, lean_object* v_inst_531_, lean_object* v_cache_532_, lean_object* v_decl_533_){
_start:
{
lean_object* v_res_534_; 
v_res_534_ = l_Std_Internal_Sat_AIG_Cache_get_x3f___redArg(v_inst_530_, v_inst_531_, v_cache_532_, v_decl_533_);
lean_dec_ref(v_cache_532_);
return v_res_534_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_get_x3f(lean_object* v_00_u03b1_535_, lean_object* v_inst_536_, lean_object* v_inst_537_, lean_object* v_decls_538_, lean_object* v_cache_539_, lean_object* v_decl_540_){
_start:
{
lean_object* v___f_541_; lean_object* v___x_542_; lean_object* v___f_543_; lean_object* v___x_544_; 
v___f_541_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_Cache_insert___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_541_, 0, v_inst_537_);
v___x_542_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_instHashableDecl_hash___boxed), 3, 2);
lean_closure_set(v___x_542_, 0, lean_box(0));
lean_closure_set(v___x_542_, 1, v_inst_536_);
v___f_543_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_543_, 0, v___f_541_);
v___x_544_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_543_, v___x_542_, v_cache_539_, v_decl_540_);
if (lean_obj_tag(v___x_544_) == 0)
{
lean_object* v___x_545_; 
v___x_545_ = lean_box(0);
return v___x_545_;
}
else
{
lean_object* v_val_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_553_; 
v_val_546_ = lean_ctor_get(v___x_544_, 0);
v_isSharedCheck_553_ = !lean_is_exclusive(v___x_544_);
if (v_isSharedCheck_553_ == 0)
{
v___x_548_ = v___x_544_;
v_isShared_549_ = v_isSharedCheck_553_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_val_546_);
lean_dec(v___x_544_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_553_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___x_551_; 
if (v_isShared_549_ == 0)
{
v___x_551_ = v___x_548_;
goto v_reusejp_550_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v_val_546_);
v___x_551_ = v_reuseFailAlloc_552_;
goto v_reusejp_550_;
}
v_reusejp_550_:
{
return v___x_551_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_get_x3f___boxed(lean_object* v_00_u03b1_554_, lean_object* v_inst_555_, lean_object* v_inst_556_, lean_object* v_decls_557_, lean_object* v_cache_558_, lean_object* v_decl_559_){
_start:
{
lean_object* v_res_560_; 
v_res_560_ = l_Std_Internal_Sat_AIG_Cache_get_x3f(v_00_u03b1_554_, v_inst_555_, v_inst_556_, v_decls_557_, v_cache_558_, v_decl_559_);
lean_dec_ref(v_cache_558_);
lean_dec_ref(v_decls_557_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___redArg(lean_object* v_inst_561_, lean_object* v_inst_562_, lean_object* v_decls_563_, lean_object* v_idx_564_, lean_object* v_map_565_){
_start:
{
lean_object* v___x_566_; uint8_t v___x_567_; 
v___x_566_ = lean_array_get_size(v_decls_563_);
v___x_567_ = lean_nat_dec_lt(v_idx_564_, v___x_566_);
if (v___x_567_ == 0)
{
lean_dec(v_idx_564_);
lean_dec_ref(v_inst_562_);
lean_dec_ref(v_inst_561_);
return v_map_565_;
}
else
{
lean_object* v___x_568_; 
v___x_568_ = lean_array_fget_borrowed(v_decls_563_, v_idx_564_);
if (lean_obj_tag(v___x_568_) == 1)
{
lean_object* v___f_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___f_573_; lean_object* v___x_574_; 
lean_inc_ref(v_inst_562_);
v___f_569_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_Cache_insert___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_569_, 0, v_inst_562_);
lean_inc_ref(v_inst_561_);
v___x_570_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_instHashableDecl_hash___boxed), 3, 2);
lean_closure_set(v___x_570_, 0, lean_box(0));
lean_closure_set(v___x_570_, 1, v_inst_561_);
v___x_571_ = lean_unsigned_to_nat(1u);
v___x_572_ = lean_nat_add(v_idx_564_, v___x_571_);
v___f_573_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_573_, 0, v___f_569_);
lean_inc_ref(v___x_568_);
v___x_574_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_573_, v___x_570_, v_map_565_, v___x_568_, v_idx_564_);
v_idx_564_ = v___x_572_;
v_map_565_ = v___x_574_;
goto _start;
}
else
{
lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_576_ = lean_unsigned_to_nat(1u);
v___x_577_ = lean_nat_add(v_idx_564_, v___x_576_);
lean_dec(v_idx_564_);
v_idx_564_ = v___x_577_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___redArg___boxed(lean_object* v_inst_579_, lean_object* v_inst_580_, lean_object* v_decls_581_, lean_object* v_idx_582_, lean_object* v_map_583_){
_start:
{
lean_object* v_res_584_; 
v_res_584_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___redArg(v_inst_579_, v_inst_580_, v_decls_581_, v_idx_582_, v_map_583_);
lean_dec_ref(v_decls_581_);
return v_res_584_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go(lean_object* v_00_u03b1_585_, lean_object* v_inst_586_, lean_object* v_inst_587_, lean_object* v_decls_588_, lean_object* v_huniq_589_, lean_object* v_idx_590_, lean_object* v_map_591_, lean_object* v_hsound_592_, lean_object* v_hcomp_593_){
_start:
{
lean_object* v___x_594_; 
v___x_594_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___redArg(v_inst_586_, v_inst_587_, v_decls_588_, v_idx_590_, v_map_591_);
return v___x_594_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___boxed(lean_object* v_00_u03b1_595_, lean_object* v_inst_596_, lean_object* v_inst_597_, lean_object* v_decls_598_, lean_object* v_huniq_599_, lean_object* v_idx_600_, lean_object* v_map_601_, lean_object* v_hsound_602_, lean_object* v_hcomp_603_){
_start:
{
lean_object* v_res_604_; 
v_res_604_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms_go(v_00_u03b1_595_, v_inst_596_, v_inst_597_, v_decls_598_, v_huniq_599_, v_idx_600_, v_map_601_, v_hsound_602_, v_hcomp_603_);
lean_dec_ref(v_decls_598_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_Basic_0__Std_Internal_Sat_AIG_Cache_ofAtoms_go_match__1_splitter___redArg(lean_object* v_x_605_, lean_object* v_h__1_606_, lean_object* v_h__2_607_, lean_object* v_h__3_608_){
_start:
{
switch(lean_obj_tag(v_x_605_))
{
case 0:
{
lean_object* v___x_609_; 
lean_dec(v_h__3_608_);
lean_dec(v_h__1_606_);
v___x_609_ = lean_apply_1(v_h__2_607_, lean_box(0));
return v___x_609_;
}
case 1:
{
lean_object* v_idx_610_; lean_object* v___x_611_; 
lean_dec(v_h__3_608_);
lean_dec(v_h__2_607_);
v_idx_610_ = lean_ctor_get(v_x_605_, 0);
lean_inc(v_idx_610_);
lean_dec_ref_known(v_x_605_, 1);
v___x_611_ = lean_apply_2(v_h__1_606_, v_idx_610_, lean_box(0));
return v___x_611_;
}
default: 
{
lean_object* v_l_612_; lean_object* v_r_613_; lean_object* v___x_614_; 
lean_dec(v_h__2_607_);
lean_dec(v_h__1_606_);
v_l_612_ = lean_ctor_get(v_x_605_, 0);
lean_inc(v_l_612_);
v_r_613_ = lean_ctor_get(v_x_605_, 1);
lean_inc(v_r_613_);
lean_dec_ref_known(v_x_605_, 2);
v___x_614_ = lean_apply_3(v_h__3_608_, v_l_612_, v_r_613_, lean_box(0));
return v___x_614_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_Basic_0__Std_Internal_Sat_AIG_Cache_ofAtoms_go_match__1_splitter(lean_object* v_00_u03b1_615_, lean_object* v_motive_616_, lean_object* v_x_617_, lean_object* v_h__1_618_, lean_object* v_h__2_619_, lean_object* v_h__3_620_){
_start:
{
switch(lean_obj_tag(v_x_617_))
{
case 0:
{
lean_object* v___x_621_; 
lean_dec(v_h__3_620_);
lean_dec(v_h__1_618_);
v___x_621_ = lean_apply_1(v_h__2_619_, lean_box(0));
return v___x_621_;
}
case 1:
{
lean_object* v_idx_622_; lean_object* v___x_623_; 
lean_dec(v_h__3_620_);
lean_dec(v_h__2_619_);
v_idx_622_ = lean_ctor_get(v_x_617_, 0);
lean_inc(v_idx_622_);
lean_dec_ref_known(v_x_617_, 1);
v___x_623_ = lean_apply_2(v_h__1_618_, v_idx_622_, lean_box(0));
return v___x_623_;
}
default: 
{
lean_object* v_l_624_; lean_object* v_r_625_; lean_object* v___x_626_; 
lean_dec(v_h__2_619_);
lean_dec(v_h__1_618_);
v_l_624_ = lean_ctor_get(v_x_617_, 0);
lean_inc(v_l_624_);
v_r_625_ = lean_ctor_get(v_x_617_, 1);
lean_inc(v_r_625_);
lean_dec_ref_known(v_x_617_, 2);
v___x_626_ = lean_apply_3(v_h__3_620_, v_l_624_, v_r_625_, lean_box(0));
return v___x_626_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms___redArg(lean_object* v_inst_627_, lean_object* v_inst_628_, lean_object* v_decls_629_){
_start:
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_630_ = lean_unsigned_to_nat(0u);
v___x_631_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1, &l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1);
v___x_632_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___redArg(v_inst_627_, v_inst_628_, v_decls_629_, v___x_630_, v___x_631_);
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms___redArg___boxed(lean_object* v_inst_633_, lean_object* v_inst_634_, lean_object* v_decls_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms___redArg(v_inst_633_, v_inst_634_, v_decls_635_);
lean_dec_ref(v_decls_635_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms(lean_object* v_00_u03b1_637_, lean_object* v_inst_638_, lean_object* v_inst_639_, lean_object* v_decls_640_, lean_object* v_huniq_641_){
_start:
{
lean_object* v___x_642_; 
v___x_642_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms___redArg(v_inst_638_, v_inst_639_, v_decls_640_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms___boxed(lean_object* v_00_u03b1_643_, lean_object* v_inst_644_, lean_object* v_inst_645_, lean_object* v_decls_646_, lean_object* v_huniq_647_){
_start:
{
lean_object* v_res_648_; 
v_res_648_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms(v_00_u03b1_643_, v_inst_644_, v_inst_645_, v_decls_646_, v_huniq_647_);
lean_dec_ref(v_decls_646_);
return v_res_648_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___redArg___closed__1(void){
_start:
{
lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; 
v___x_653_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1, &l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1);
v___x_654_ = ((lean_object*)(l_Std_Internal_Sat_AIG_empty___redArg___closed__0));
v___x_655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_655_, 0, v___x_654_);
lean_ctor_set(v___x_655_, 1, v___x_653_);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty___redArg(){
_start:
{
lean_object* v___x_657_; 
v___x_657_ = lean_obj_once(&l_Std_Internal_Sat_AIG_empty___redArg___closed__1, &l_Std_Internal_Sat_AIG_empty___redArg___closed__1_once, _init_l_Std_Internal_Sat_AIG_empty___redArg___closed__1);
return v___x_657_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty___redArg___boxed(lean_object* v___dummy_658_){
_start:
{
lean_object* v_res_659_; 
v_res_659_ = l_Std_Internal_Sat_AIG_empty___redArg();
return v_res_659_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___closed__0(void){
_start:
{
lean_object* v___x_660_; 
v___x_660_ = l_Std_Internal_Sat_AIG_empty___redArg();
return v___x_660_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty(lean_object* v_00_u03b1_661_, lean_object* v_inst_662_, lean_object* v_inst_663_){
_start:
{
lean_object* v___x_664_; 
v___x_664_ = lean_obj_once(&l_Std_Internal_Sat_AIG_empty___closed__0, &l_Std_Internal_Sat_AIG_empty___closed__0_once, _init_l_Std_Internal_Sat_AIG_empty___closed__0);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty___boxed(lean_object* v_00_u03b1_665_, lean_object* v_inst_666_, lean_object* v_inst_667_){
_start:
{
lean_object* v_res_668_; 
v_res_668_ = l_Std_Internal_Sat_AIG_empty(v_00_u03b1_665_, v_inst_666_, v_inst_667_);
lean_dec_ref(v_inst_667_);
lean_dec_ref(v_inst_666_);
return v_res_668_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instMembership___redArg(){
_start:
{
lean_object* v___x_670_; 
v___x_670_ = lean_box(0);
return v___x_670_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instMembership___redArg___boxed(lean_object* v___dummy_671_){
_start:
{
lean_object* v_res_672_; 
v_res_672_ = l_Std_Internal_Sat_AIG_instMembership___redArg();
return v_res_672_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instMembership(lean_object* v_00_u03b1_673_, lean_object* v_inst_674_, lean_object* v_inst_675_){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = lean_box(0);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instMembership___boxed(lean_object* v_00_u03b1_677_, lean_object* v_inst_678_, lean_object* v_inst_679_){
_start:
{
lean_object* v_res_680_; 
v_res_680_ = l_Std_Internal_Sat_AIG_instMembership(v_00_u03b1_677_, v_inst_678_, v_inst_679_);
lean_dec_ref(v_inst_679_);
lean_dec_ref(v_inst_678_);
return v_res_680_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_cast___redArg(lean_object* v_ref_681_){
_start:
{
lean_object* v_gate_682_; uint8_t v_invert_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_690_; 
v_gate_682_ = lean_ctor_get(v_ref_681_, 0);
v_invert_683_ = lean_ctor_get_uint8(v_ref_681_, sizeof(void*)*1);
v_isSharedCheck_690_ = !lean_is_exclusive(v_ref_681_);
if (v_isSharedCheck_690_ == 0)
{
v___x_685_ = v_ref_681_;
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_gate_682_);
lean_dec(v_ref_681_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v___x_688_; 
if (v_isShared_686_ == 0)
{
v___x_688_ = v___x_685_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_gate_682_);
lean_ctor_set_uint8(v_reuseFailAlloc_689_, sizeof(void*)*1, v_invert_683_);
v___x_688_ = v_reuseFailAlloc_689_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
return v___x_688_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_cast(lean_object* v_00_u03b1_691_, lean_object* v_inst_692_, lean_object* v_inst_693_, lean_object* v_aig1_694_, lean_object* v_aig2_695_, lean_object* v_ref_696_, lean_object* v_h_697_){
_start:
{
lean_object* v_gate_698_; uint8_t v_invert_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_706_; 
v_gate_698_ = lean_ctor_get(v_ref_696_, 0);
v_invert_699_ = lean_ctor_get_uint8(v_ref_696_, sizeof(void*)*1);
v_isSharedCheck_706_ = !lean_is_exclusive(v_ref_696_);
if (v_isSharedCheck_706_ == 0)
{
v___x_701_ = v_ref_696_;
v_isShared_702_ = v_isSharedCheck_706_;
goto v_resetjp_700_;
}
else
{
lean_inc(v_gate_698_);
lean_dec(v_ref_696_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_706_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v___x_704_; 
if (v_isShared_702_ == 0)
{
v___x_704_ = v___x_701_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v_gate_698_);
lean_ctor_set_uint8(v_reuseFailAlloc_705_, sizeof(void*)*1, v_invert_699_);
v___x_704_ = v_reuseFailAlloc_705_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
return v___x_704_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_cast___boxed(lean_object* v_00_u03b1_707_, lean_object* v_inst_708_, lean_object* v_inst_709_, lean_object* v_aig1_710_, lean_object* v_aig2_711_, lean_object* v_ref_712_, lean_object* v_h_713_){
_start:
{
lean_object* v_res_714_; 
v_res_714_ = l_Std_Internal_Sat_AIG_Ref_cast(v_00_u03b1_707_, v_inst_708_, v_inst_709_, v_aig1_710_, v_aig2_711_, v_ref_712_, v_h_713_);
lean_dec_ref(v_aig2_711_);
lean_dec_ref(v_aig1_710_);
lean_dec_ref(v_inst_709_);
lean_dec_ref(v_inst_708_);
return v_res_714_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_flip___redArg(lean_object* v_ref_715_, uint8_t v_inv_716_){
_start:
{
lean_object* v_gate_717_; uint8_t v_invert_718_; lean_object* v___x_720_; uint8_t v_isShared_721_; uint8_t v_isSharedCheck_730_; 
v_gate_717_ = lean_ctor_get(v_ref_715_, 0);
v_invert_718_ = lean_ctor_get_uint8(v_ref_715_, sizeof(void*)*1);
v_isSharedCheck_730_ = !lean_is_exclusive(v_ref_715_);
if (v_isSharedCheck_730_ == 0)
{
v___x_720_ = v_ref_715_;
v_isShared_721_ = v_isSharedCheck_730_;
goto v_resetjp_719_;
}
else
{
lean_inc(v_gate_717_);
lean_dec(v_ref_715_);
v___x_720_ = lean_box(0);
v_isShared_721_ = v_isSharedCheck_730_;
goto v_resetjp_719_;
}
v_resetjp_719_:
{
if (v_invert_718_ == 0)
{
if (v_inv_716_ == 0)
{
lean_del_object(v___x_720_);
goto v___jp_727_;
}
else
{
goto v___jp_722_;
}
}
else
{
if (v_inv_716_ == 0)
{
goto v___jp_722_;
}
else
{
lean_del_object(v___x_720_);
goto v___jp_727_;
}
}
v___jp_722_:
{
uint8_t v___x_723_; lean_object* v___x_725_; 
v___x_723_ = 1;
if (v_isShared_721_ == 0)
{
v___x_725_ = v___x_720_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_726_; 
v_reuseFailAlloc_726_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_726_, 0, v_gate_717_);
v___x_725_ = v_reuseFailAlloc_726_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
lean_ctor_set_uint8(v___x_725_, sizeof(void*)*1, v___x_723_);
return v___x_725_;
}
}
v___jp_727_:
{
uint8_t v___x_728_; lean_object* v___x_729_; 
v___x_728_ = 0;
v___x_729_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_729_, 0, v_gate_717_);
lean_ctor_set_uint8(v___x_729_, sizeof(void*)*1, v___x_728_);
return v___x_729_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_flip___redArg___boxed(lean_object* v_ref_731_, lean_object* v_inv_732_){
_start:
{
uint8_t v_inv_boxed_733_; lean_object* v_res_734_; 
v_inv_boxed_733_ = lean_unbox(v_inv_732_);
v_res_734_ = l_Std_Internal_Sat_AIG_Ref_flip___redArg(v_ref_731_, v_inv_boxed_733_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_flip(lean_object* v_00_u03b1_735_, lean_object* v_inst_736_, lean_object* v_inst_737_, lean_object* v_aig_738_, lean_object* v_ref_739_, uint8_t v_inv_740_){
_start:
{
lean_object* v_gate_741_; uint8_t v_invert_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_754_; 
v_gate_741_ = lean_ctor_get(v_ref_739_, 0);
v_invert_742_ = lean_ctor_get_uint8(v_ref_739_, sizeof(void*)*1);
v_isSharedCheck_754_ = !lean_is_exclusive(v_ref_739_);
if (v_isSharedCheck_754_ == 0)
{
v___x_744_ = v_ref_739_;
v_isShared_745_ = v_isSharedCheck_754_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_gate_741_);
lean_dec(v_ref_739_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_754_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
if (v_invert_742_ == 0)
{
if (v_inv_740_ == 0)
{
lean_del_object(v___x_744_);
goto v___jp_751_;
}
else
{
goto v___jp_746_;
}
}
else
{
if (v_inv_740_ == 0)
{
goto v___jp_746_;
}
else
{
lean_del_object(v___x_744_);
goto v___jp_751_;
}
}
v___jp_746_:
{
uint8_t v___x_747_; lean_object* v___x_749_; 
v___x_747_ = 1;
if (v_isShared_745_ == 0)
{
v___x_749_ = v___x_744_;
goto v_reusejp_748_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v_gate_741_);
v___x_749_ = v_reuseFailAlloc_750_;
goto v_reusejp_748_;
}
v_reusejp_748_:
{
lean_ctor_set_uint8(v___x_749_, sizeof(void*)*1, v___x_747_);
return v___x_749_;
}
}
v___jp_751_:
{
uint8_t v___x_752_; lean_object* v___x_753_; 
v___x_752_ = 0;
v___x_753_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_753_, 0, v_gate_741_);
lean_ctor_set_uint8(v___x_753_, sizeof(void*)*1, v___x_752_);
return v___x_753_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_flip___boxed(lean_object* v_00_u03b1_755_, lean_object* v_inst_756_, lean_object* v_inst_757_, lean_object* v_aig_758_, lean_object* v_ref_759_, lean_object* v_inv_760_){
_start:
{
uint8_t v_inv_boxed_761_; lean_object* v_res_762_; 
v_inv_boxed_761_ = lean_unbox(v_inv_760_);
v_res_762_ = l_Std_Internal_Sat_AIG_Ref_flip(v_00_u03b1_755_, v_inst_756_, v_inst_757_, v_aig_758_, v_ref_759_, v_inv_boxed_761_);
lean_dec_ref(v_aig_758_);
lean_dec_ref(v_inst_757_);
lean_dec_ref(v_inst_756_);
return v_res_762_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_not___redArg(lean_object* v_ref_763_){
_start:
{
uint8_t v_invert_764_; 
v_invert_764_ = lean_ctor_get_uint8(v_ref_763_, sizeof(void*)*1);
if (v_invert_764_ == 0)
{
lean_object* v_gate_765_; lean_object* v___x_767_; uint8_t v_isShared_768_; uint8_t v_isSharedCheck_773_; 
v_gate_765_ = lean_ctor_get(v_ref_763_, 0);
v_isSharedCheck_773_ = !lean_is_exclusive(v_ref_763_);
if (v_isSharedCheck_773_ == 0)
{
v___x_767_ = v_ref_763_;
v_isShared_768_ = v_isSharedCheck_773_;
goto v_resetjp_766_;
}
else
{
lean_inc(v_gate_765_);
lean_dec(v_ref_763_);
v___x_767_ = lean_box(0);
v_isShared_768_ = v_isSharedCheck_773_;
goto v_resetjp_766_;
}
v_resetjp_766_:
{
uint8_t v___x_769_; lean_object* v___x_771_; 
v___x_769_ = 1;
if (v_isShared_768_ == 0)
{
v___x_771_ = v___x_767_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_gate_765_);
v___x_771_ = v_reuseFailAlloc_772_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
lean_ctor_set_uint8(v___x_771_, sizeof(void*)*1, v___x_769_);
return v___x_771_;
}
}
}
else
{
lean_object* v_gate_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_782_; 
v_gate_774_ = lean_ctor_get(v_ref_763_, 0);
v_isSharedCheck_782_ = !lean_is_exclusive(v_ref_763_);
if (v_isSharedCheck_782_ == 0)
{
v___x_776_ = v_ref_763_;
v_isShared_777_ = v_isSharedCheck_782_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_gate_774_);
lean_dec(v_ref_763_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_782_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
uint8_t v___x_778_; lean_object* v___x_780_; 
v___x_778_ = 0;
if (v_isShared_777_ == 0)
{
v___x_780_ = v___x_776_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v_gate_774_);
v___x_780_ = v_reuseFailAlloc_781_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
lean_ctor_set_uint8(v___x_780_, sizeof(void*)*1, v___x_778_);
return v___x_780_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_not(lean_object* v_00_u03b1_783_, lean_object* v_inst_784_, lean_object* v_inst_785_, lean_object* v_aig_786_, lean_object* v_ref_787_){
_start:
{
uint8_t v_invert_788_; 
v_invert_788_ = lean_ctor_get_uint8(v_ref_787_, sizeof(void*)*1);
if (v_invert_788_ == 0)
{
lean_object* v_gate_789_; lean_object* v___x_791_; uint8_t v_isShared_792_; uint8_t v_isSharedCheck_797_; 
v_gate_789_ = lean_ctor_get(v_ref_787_, 0);
v_isSharedCheck_797_ = !lean_is_exclusive(v_ref_787_);
if (v_isSharedCheck_797_ == 0)
{
v___x_791_ = v_ref_787_;
v_isShared_792_ = v_isSharedCheck_797_;
goto v_resetjp_790_;
}
else
{
lean_inc(v_gate_789_);
lean_dec(v_ref_787_);
v___x_791_ = lean_box(0);
v_isShared_792_ = v_isSharedCheck_797_;
goto v_resetjp_790_;
}
v_resetjp_790_:
{
uint8_t v___x_793_; lean_object* v___x_795_; 
v___x_793_ = 1;
if (v_isShared_792_ == 0)
{
v___x_795_ = v___x_791_;
goto v_reusejp_794_;
}
else
{
lean_object* v_reuseFailAlloc_796_; 
v_reuseFailAlloc_796_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_796_, 0, v_gate_789_);
v___x_795_ = v_reuseFailAlloc_796_;
goto v_reusejp_794_;
}
v_reusejp_794_:
{
lean_ctor_set_uint8(v___x_795_, sizeof(void*)*1, v___x_793_);
return v___x_795_;
}
}
}
else
{
lean_object* v_gate_798_; lean_object* v___x_800_; uint8_t v_isShared_801_; uint8_t v_isSharedCheck_806_; 
v_gate_798_ = lean_ctor_get(v_ref_787_, 0);
v_isSharedCheck_806_ = !lean_is_exclusive(v_ref_787_);
if (v_isSharedCheck_806_ == 0)
{
v___x_800_ = v_ref_787_;
v_isShared_801_ = v_isSharedCheck_806_;
goto v_resetjp_799_;
}
else
{
lean_inc(v_gate_798_);
lean_dec(v_ref_787_);
v___x_800_ = lean_box(0);
v_isShared_801_ = v_isSharedCheck_806_;
goto v_resetjp_799_;
}
v_resetjp_799_:
{
uint8_t v___x_802_; lean_object* v___x_804_; 
v___x_802_ = 0;
if (v_isShared_801_ == 0)
{
v___x_804_ = v___x_800_;
goto v_reusejp_803_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v_gate_798_);
v___x_804_ = v_reuseFailAlloc_805_;
goto v_reusejp_803_;
}
v_reusejp_803_:
{
lean_ctor_set_uint8(v___x_804_, sizeof(void*)*1, v___x_802_);
return v___x_804_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_not___boxed(lean_object* v_00_u03b1_807_, lean_object* v_inst_808_, lean_object* v_inst_809_, lean_object* v_aig_810_, lean_object* v_ref_811_){
_start:
{
lean_object* v_res_812_; 
v_res_812_ = l_Std_Internal_Sat_AIG_Ref_not(v_00_u03b1_807_, v_inst_808_, v_inst_809_, v_aig_810_, v_ref_811_);
lean_dec_ref(v_aig_810_);
lean_dec_ref(v_inst_809_);
lean_dec_ref(v_inst_808_);
return v_res_812_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_cast___redArg(lean_object* v_input_813_){
_start:
{
lean_object* v_lhs_814_; lean_object* v_rhs_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_840_; 
v_lhs_814_ = lean_ctor_get(v_input_813_, 0);
v_rhs_815_ = lean_ctor_get(v_input_813_, 1);
v_isSharedCheck_840_ = !lean_is_exclusive(v_input_813_);
if (v_isSharedCheck_840_ == 0)
{
v___x_817_ = v_input_813_;
v_isShared_818_ = v_isSharedCheck_840_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_rhs_815_);
lean_inc(v_lhs_814_);
lean_dec(v_input_813_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_840_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v_gate_819_; uint8_t v_invert_820_; lean_object* v___x_822_; uint8_t v_isShared_823_; uint8_t v_isSharedCheck_839_; 
v_gate_819_ = lean_ctor_get(v_lhs_814_, 0);
v_invert_820_ = lean_ctor_get_uint8(v_lhs_814_, sizeof(void*)*1);
v_isSharedCheck_839_ = !lean_is_exclusive(v_lhs_814_);
if (v_isSharedCheck_839_ == 0)
{
v___x_822_ = v_lhs_814_;
v_isShared_823_ = v_isSharedCheck_839_;
goto v_resetjp_821_;
}
else
{
lean_inc(v_gate_819_);
lean_dec(v_lhs_814_);
v___x_822_ = lean_box(0);
v_isShared_823_ = v_isSharedCheck_839_;
goto v_resetjp_821_;
}
v_resetjp_821_:
{
lean_object* v_gate_824_; uint8_t v_invert_825_; lean_object* v___x_827_; uint8_t v_isShared_828_; uint8_t v_isSharedCheck_838_; 
v_gate_824_ = lean_ctor_get(v_rhs_815_, 0);
v_invert_825_ = lean_ctor_get_uint8(v_rhs_815_, sizeof(void*)*1);
v_isSharedCheck_838_ = !lean_is_exclusive(v_rhs_815_);
if (v_isSharedCheck_838_ == 0)
{
v___x_827_ = v_rhs_815_;
v_isShared_828_ = v_isSharedCheck_838_;
goto v_resetjp_826_;
}
else
{
lean_inc(v_gate_824_);
lean_dec(v_rhs_815_);
v___x_827_ = lean_box(0);
v_isShared_828_ = v_isSharedCheck_838_;
goto v_resetjp_826_;
}
v_resetjp_826_:
{
lean_object* v___x_830_; 
if (v_isShared_828_ == 0)
{
lean_ctor_set(v___x_827_, 0, v_gate_819_);
v___x_830_ = v___x_827_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v_gate_819_);
v___x_830_ = v_reuseFailAlloc_837_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
lean_object* v___x_832_; 
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*1, v_invert_820_);
if (v_isShared_823_ == 0)
{
lean_ctor_set(v___x_822_, 0, v_gate_824_);
v___x_832_ = v___x_822_;
goto v_reusejp_831_;
}
else
{
lean_object* v_reuseFailAlloc_836_; 
v_reuseFailAlloc_836_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_836_, 0, v_gate_824_);
v___x_832_ = v_reuseFailAlloc_836_;
goto v_reusejp_831_;
}
v_reusejp_831_:
{
lean_object* v___x_834_; 
lean_ctor_set_uint8(v___x_832_, sizeof(void*)*1, v_invert_825_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_832_);
lean_ctor_set(v___x_817_, 0, v___x_830_);
v___x_834_ = v___x_817_;
goto v_reusejp_833_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v___x_830_);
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
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_cast(lean_object* v_00_u03b1_841_, lean_object* v_inst_842_, lean_object* v_inst_843_, lean_object* v_aig1_844_, lean_object* v_aig2_845_, lean_object* v_input_846_, lean_object* v_h_847_){
_start:
{
lean_object* v_lhs_848_; lean_object* v_rhs_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_874_; 
v_lhs_848_ = lean_ctor_get(v_input_846_, 0);
v_rhs_849_ = lean_ctor_get(v_input_846_, 1);
v_isSharedCheck_874_ = !lean_is_exclusive(v_input_846_);
if (v_isSharedCheck_874_ == 0)
{
v___x_851_ = v_input_846_;
v_isShared_852_ = v_isSharedCheck_874_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_rhs_849_);
lean_inc(v_lhs_848_);
lean_dec(v_input_846_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_874_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
lean_object* v_gate_853_; uint8_t v_invert_854_; lean_object* v___x_856_; uint8_t v_isShared_857_; uint8_t v_isSharedCheck_873_; 
v_gate_853_ = lean_ctor_get(v_lhs_848_, 0);
v_invert_854_ = lean_ctor_get_uint8(v_lhs_848_, sizeof(void*)*1);
v_isSharedCheck_873_ = !lean_is_exclusive(v_lhs_848_);
if (v_isSharedCheck_873_ == 0)
{
v___x_856_ = v_lhs_848_;
v_isShared_857_ = v_isSharedCheck_873_;
goto v_resetjp_855_;
}
else
{
lean_inc(v_gate_853_);
lean_dec(v_lhs_848_);
v___x_856_ = lean_box(0);
v_isShared_857_ = v_isSharedCheck_873_;
goto v_resetjp_855_;
}
v_resetjp_855_:
{
lean_object* v_gate_858_; uint8_t v_invert_859_; lean_object* v___x_861_; uint8_t v_isShared_862_; uint8_t v_isSharedCheck_872_; 
v_gate_858_ = lean_ctor_get(v_rhs_849_, 0);
v_invert_859_ = lean_ctor_get_uint8(v_rhs_849_, sizeof(void*)*1);
v_isSharedCheck_872_ = !lean_is_exclusive(v_rhs_849_);
if (v_isSharedCheck_872_ == 0)
{
v___x_861_ = v_rhs_849_;
v_isShared_862_ = v_isSharedCheck_872_;
goto v_resetjp_860_;
}
else
{
lean_inc(v_gate_858_);
lean_dec(v_rhs_849_);
v___x_861_ = lean_box(0);
v_isShared_862_ = v_isSharedCheck_872_;
goto v_resetjp_860_;
}
v_resetjp_860_:
{
lean_object* v___x_864_; 
if (v_isShared_862_ == 0)
{
lean_ctor_set(v___x_861_, 0, v_gate_853_);
v___x_864_ = v___x_861_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_871_; 
v_reuseFailAlloc_871_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_871_, 0, v_gate_853_);
v___x_864_ = v_reuseFailAlloc_871_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
lean_object* v___x_866_; 
lean_ctor_set_uint8(v___x_864_, sizeof(void*)*1, v_invert_854_);
if (v_isShared_857_ == 0)
{
lean_ctor_set(v___x_856_, 0, v_gate_858_);
v___x_866_ = v___x_856_;
goto v_reusejp_865_;
}
else
{
lean_object* v_reuseFailAlloc_870_; 
v_reuseFailAlloc_870_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_870_, 0, v_gate_858_);
v___x_866_ = v_reuseFailAlloc_870_;
goto v_reusejp_865_;
}
v_reusejp_865_:
{
lean_object* v___x_868_; 
lean_ctor_set_uint8(v___x_866_, sizeof(void*)*1, v_invert_859_);
if (v_isShared_852_ == 0)
{
lean_ctor_set(v___x_851_, 1, v___x_866_);
lean_ctor_set(v___x_851_, 0, v___x_864_);
v___x_868_ = v___x_851_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v___x_864_);
lean_ctor_set(v_reuseFailAlloc_869_, 1, v___x_866_);
v___x_868_ = v_reuseFailAlloc_869_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
return v___x_868_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_cast___boxed(lean_object* v_00_u03b1_875_, lean_object* v_inst_876_, lean_object* v_inst_877_, lean_object* v_aig1_878_, lean_object* v_aig2_879_, lean_object* v_input_880_, lean_object* v_h_881_){
_start:
{
lean_object* v_res_882_; 
v_res_882_ = l_Std_Internal_Sat_AIG_BinaryInput_cast(v_00_u03b1_875_, v_inst_876_, v_inst_877_, v_aig1_878_, v_aig2_879_, v_input_880_, v_h_881_);
lean_dec_ref(v_aig2_879_);
lean_dec_ref(v_aig1_878_);
lean_dec_ref(v_inst_877_);
lean_dec_ref(v_inst_876_);
return v_res_882_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_invert___redArg(lean_object* v_input_883_, uint8_t v_linv_884_, uint8_t v_rinv_885_){
_start:
{
lean_object* v___y_887_; lean_object* v___y_888_; lean_object* v___y_893_; lean_object* v___y_894_; lean_object* v_lhs_898_; lean_object* v_rhs_899_; lean_object* v___y_901_; lean_object* v_gate_907_; uint8_t v_invert_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_920_; 
v_lhs_898_ = lean_ctor_get(v_input_883_, 0);
lean_inc_ref(v_lhs_898_);
v_rhs_899_ = lean_ctor_get(v_input_883_, 1);
lean_inc_ref(v_rhs_899_);
lean_dec_ref(v_input_883_);
v_gate_907_ = lean_ctor_get(v_lhs_898_, 0);
v_invert_908_ = lean_ctor_get_uint8(v_lhs_898_, sizeof(void*)*1);
v_isSharedCheck_920_ = !lean_is_exclusive(v_lhs_898_);
if (v_isSharedCheck_920_ == 0)
{
v___x_910_ = v_lhs_898_;
v_isShared_911_ = v_isSharedCheck_920_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_gate_907_);
lean_dec(v_lhs_898_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_920_;
goto v_resetjp_909_;
}
v___jp_886_:
{
uint8_t v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_889_ = 0;
v___x_890_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_890_, 0, v___y_888_);
lean_ctor_set_uint8(v___x_890_, sizeof(void*)*1, v___x_889_);
v___x_891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_891_, 0, v___y_887_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
return v___x_891_;
}
v___jp_892_:
{
uint8_t v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
v___x_895_ = 1;
v___x_896_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_896_, 0, v___y_894_);
lean_ctor_set_uint8(v___x_896_, sizeof(void*)*1, v___x_895_);
v___x_897_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_897_, 0, v___y_893_);
lean_ctor_set(v___x_897_, 1, v___x_896_);
return v___x_897_;
}
v___jp_900_:
{
uint8_t v_invert_902_; 
v_invert_902_ = lean_ctor_get_uint8(v_rhs_899_, sizeof(void*)*1);
if (v_invert_902_ == 0)
{
if (v_rinv_885_ == 0)
{
lean_object* v_gate_903_; 
v_gate_903_ = lean_ctor_get(v_rhs_899_, 0);
lean_inc(v_gate_903_);
lean_dec_ref(v_rhs_899_);
v___y_887_ = v___y_901_;
v___y_888_ = v_gate_903_;
goto v___jp_886_;
}
else
{
lean_object* v_gate_904_; 
v_gate_904_ = lean_ctor_get(v_rhs_899_, 0);
lean_inc(v_gate_904_);
lean_dec_ref(v_rhs_899_);
v___y_893_ = v___y_901_;
v___y_894_ = v_gate_904_;
goto v___jp_892_;
}
}
else
{
if (v_rinv_885_ == 0)
{
lean_object* v_gate_905_; 
v_gate_905_ = lean_ctor_get(v_rhs_899_, 0);
lean_inc(v_gate_905_);
lean_dec_ref(v_rhs_899_);
v___y_893_ = v___y_901_;
v___y_894_ = v_gate_905_;
goto v___jp_892_;
}
else
{
lean_object* v_gate_906_; 
v_gate_906_ = lean_ctor_get(v_rhs_899_, 0);
lean_inc(v_gate_906_);
lean_dec_ref(v_rhs_899_);
v___y_887_ = v___y_901_;
v___y_888_ = v_gate_906_;
goto v___jp_886_;
}
}
}
v_resetjp_909_:
{
if (v_invert_908_ == 0)
{
if (v_linv_884_ == 0)
{
lean_del_object(v___x_910_);
goto v___jp_917_;
}
else
{
goto v___jp_912_;
}
}
else
{
if (v_linv_884_ == 0)
{
goto v___jp_912_;
}
else
{
lean_del_object(v___x_910_);
goto v___jp_917_;
}
}
v___jp_912_:
{
uint8_t v___x_913_; lean_object* v___x_915_; 
v___x_913_ = 1;
if (v_isShared_911_ == 0)
{
v___x_915_ = v___x_910_;
goto v_reusejp_914_;
}
else
{
lean_object* v_reuseFailAlloc_916_; 
v_reuseFailAlloc_916_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_916_, 0, v_gate_907_);
v___x_915_ = v_reuseFailAlloc_916_;
goto v_reusejp_914_;
}
v_reusejp_914_:
{
lean_ctor_set_uint8(v___x_915_, sizeof(void*)*1, v___x_913_);
v___y_901_ = v___x_915_;
goto v___jp_900_;
}
}
v___jp_917_:
{
uint8_t v___x_918_; lean_object* v___x_919_; 
v___x_918_ = 0;
v___x_919_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_919_, 0, v_gate_907_);
lean_ctor_set_uint8(v___x_919_, sizeof(void*)*1, v___x_918_);
v___y_901_ = v___x_919_;
goto v___jp_900_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_invert___redArg___boxed(lean_object* v_input_921_, lean_object* v_linv_922_, lean_object* v_rinv_923_){
_start:
{
uint8_t v_linv_boxed_924_; uint8_t v_rinv_boxed_925_; lean_object* v_res_926_; 
v_linv_boxed_924_ = lean_unbox(v_linv_922_);
v_rinv_boxed_925_ = lean_unbox(v_rinv_923_);
v_res_926_ = l_Std_Internal_Sat_AIG_BinaryInput_invert___redArg(v_input_921_, v_linv_boxed_924_, v_rinv_boxed_925_);
return v_res_926_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_invert(lean_object* v_00_u03b1_927_, lean_object* v_inst_928_, lean_object* v_inst_929_, lean_object* v_aig_930_, lean_object* v_input_931_, uint8_t v_linv_932_, uint8_t v_rinv_933_){
_start:
{
lean_object* v___y_935_; lean_object* v___y_936_; lean_object* v___y_941_; lean_object* v___y_942_; lean_object* v_lhs_946_; lean_object* v_rhs_947_; lean_object* v___y_949_; lean_object* v_gate_955_; uint8_t v_invert_956_; lean_object* v___x_958_; uint8_t v_isShared_959_; uint8_t v_isSharedCheck_968_; 
v_lhs_946_ = lean_ctor_get(v_input_931_, 0);
lean_inc_ref(v_lhs_946_);
v_rhs_947_ = lean_ctor_get(v_input_931_, 1);
lean_inc_ref(v_rhs_947_);
lean_dec_ref(v_input_931_);
v_gate_955_ = lean_ctor_get(v_lhs_946_, 0);
v_invert_956_ = lean_ctor_get_uint8(v_lhs_946_, sizeof(void*)*1);
v_isSharedCheck_968_ = !lean_is_exclusive(v_lhs_946_);
if (v_isSharedCheck_968_ == 0)
{
v___x_958_ = v_lhs_946_;
v_isShared_959_ = v_isSharedCheck_968_;
goto v_resetjp_957_;
}
else
{
lean_inc(v_gate_955_);
lean_dec(v_lhs_946_);
v___x_958_ = lean_box(0);
v_isShared_959_ = v_isSharedCheck_968_;
goto v_resetjp_957_;
}
v___jp_934_:
{
uint8_t v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; 
v___x_937_ = 0;
v___x_938_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_938_, 0, v___y_936_);
lean_ctor_set_uint8(v___x_938_, sizeof(void*)*1, v___x_937_);
v___x_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_939_, 0, v___y_935_);
lean_ctor_set(v___x_939_, 1, v___x_938_);
return v___x_939_;
}
v___jp_940_:
{
uint8_t v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; 
v___x_943_ = 1;
v___x_944_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_944_, 0, v___y_942_);
lean_ctor_set_uint8(v___x_944_, sizeof(void*)*1, v___x_943_);
v___x_945_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_945_, 0, v___y_941_);
lean_ctor_set(v___x_945_, 1, v___x_944_);
return v___x_945_;
}
v___jp_948_:
{
uint8_t v_invert_950_; 
v_invert_950_ = lean_ctor_get_uint8(v_rhs_947_, sizeof(void*)*1);
if (v_invert_950_ == 0)
{
if (v_rinv_933_ == 0)
{
lean_object* v_gate_951_; 
v_gate_951_ = lean_ctor_get(v_rhs_947_, 0);
lean_inc(v_gate_951_);
lean_dec_ref(v_rhs_947_);
v___y_935_ = v___y_949_;
v___y_936_ = v_gate_951_;
goto v___jp_934_;
}
else
{
lean_object* v_gate_952_; 
v_gate_952_ = lean_ctor_get(v_rhs_947_, 0);
lean_inc(v_gate_952_);
lean_dec_ref(v_rhs_947_);
v___y_941_ = v___y_949_;
v___y_942_ = v_gate_952_;
goto v___jp_940_;
}
}
else
{
if (v_rinv_933_ == 0)
{
lean_object* v_gate_953_; 
v_gate_953_ = lean_ctor_get(v_rhs_947_, 0);
lean_inc(v_gate_953_);
lean_dec_ref(v_rhs_947_);
v___y_941_ = v___y_949_;
v___y_942_ = v_gate_953_;
goto v___jp_940_;
}
else
{
lean_object* v_gate_954_; 
v_gate_954_ = lean_ctor_get(v_rhs_947_, 0);
lean_inc(v_gate_954_);
lean_dec_ref(v_rhs_947_);
v___y_935_ = v___y_949_;
v___y_936_ = v_gate_954_;
goto v___jp_934_;
}
}
}
v_resetjp_957_:
{
if (v_invert_956_ == 0)
{
if (v_linv_932_ == 0)
{
lean_del_object(v___x_958_);
goto v___jp_965_;
}
else
{
goto v___jp_960_;
}
}
else
{
if (v_linv_932_ == 0)
{
goto v___jp_960_;
}
else
{
lean_del_object(v___x_958_);
goto v___jp_965_;
}
}
v___jp_960_:
{
uint8_t v___x_961_; lean_object* v___x_963_; 
v___x_961_ = 1;
if (v_isShared_959_ == 0)
{
v___x_963_ = v___x_958_;
goto v_reusejp_962_;
}
else
{
lean_object* v_reuseFailAlloc_964_; 
v_reuseFailAlloc_964_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_964_, 0, v_gate_955_);
v___x_963_ = v_reuseFailAlloc_964_;
goto v_reusejp_962_;
}
v_reusejp_962_:
{
lean_ctor_set_uint8(v___x_963_, sizeof(void*)*1, v___x_961_);
v___y_949_ = v___x_963_;
goto v___jp_948_;
}
}
v___jp_965_:
{
uint8_t v___x_966_; lean_object* v___x_967_; 
v___x_966_ = 0;
v___x_967_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_967_, 0, v_gate_955_);
lean_ctor_set_uint8(v___x_967_, sizeof(void*)*1, v___x_966_);
v___y_949_ = v___x_967_;
goto v___jp_948_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_invert___boxed(lean_object* v_00_u03b1_969_, lean_object* v_inst_970_, lean_object* v_inst_971_, lean_object* v_aig_972_, lean_object* v_input_973_, lean_object* v_linv_974_, lean_object* v_rinv_975_){
_start:
{
uint8_t v_linv_boxed_976_; uint8_t v_rinv_boxed_977_; lean_object* v_res_978_; 
v_linv_boxed_976_ = lean_unbox(v_linv_974_);
v_rinv_boxed_977_ = lean_unbox(v_rinv_975_);
v_res_978_ = l_Std_Internal_Sat_AIG_BinaryInput_invert(v_00_u03b1_969_, v_inst_970_, v_inst_971_, v_aig_972_, v_input_973_, v_linv_boxed_976_, v_rinv_boxed_977_);
lean_dec_ref(v_aig_972_);
lean_dec_ref(v_inst_971_);
lean_dec_ref(v_inst_970_);
return v_res_978_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_TernaryInput_cast___redArg(lean_object* v_input_979_){
_start:
{
lean_object* v_discr_980_; lean_object* v_lhs_981_; lean_object* v_rhs_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_1016_; 
v_discr_980_ = lean_ctor_get(v_input_979_, 0);
v_lhs_981_ = lean_ctor_get(v_input_979_, 1);
v_rhs_982_ = lean_ctor_get(v_input_979_, 2);
v_isSharedCheck_1016_ = !lean_is_exclusive(v_input_979_);
if (v_isSharedCheck_1016_ == 0)
{
v___x_984_ = v_input_979_;
v_isShared_985_ = v_isSharedCheck_1016_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_rhs_982_);
lean_inc(v_lhs_981_);
lean_inc(v_discr_980_);
lean_dec(v_input_979_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_1016_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v_gate_986_; uint8_t v_invert_987_; lean_object* v___x_989_; uint8_t v_isShared_990_; uint8_t v_isSharedCheck_1015_; 
v_gate_986_ = lean_ctor_get(v_discr_980_, 0);
v_invert_987_ = lean_ctor_get_uint8(v_discr_980_, sizeof(void*)*1);
v_isSharedCheck_1015_ = !lean_is_exclusive(v_discr_980_);
if (v_isSharedCheck_1015_ == 0)
{
v___x_989_ = v_discr_980_;
v_isShared_990_ = v_isSharedCheck_1015_;
goto v_resetjp_988_;
}
else
{
lean_inc(v_gate_986_);
lean_dec(v_discr_980_);
v___x_989_ = lean_box(0);
v_isShared_990_ = v_isSharedCheck_1015_;
goto v_resetjp_988_;
}
v_resetjp_988_:
{
lean_object* v_gate_991_; uint8_t v_invert_992_; lean_object* v___x_994_; uint8_t v_isShared_995_; uint8_t v_isSharedCheck_1014_; 
v_gate_991_ = lean_ctor_get(v_lhs_981_, 0);
v_invert_992_ = lean_ctor_get_uint8(v_lhs_981_, sizeof(void*)*1);
v_isSharedCheck_1014_ = !lean_is_exclusive(v_lhs_981_);
if (v_isSharedCheck_1014_ == 0)
{
v___x_994_ = v_lhs_981_;
v_isShared_995_ = v_isSharedCheck_1014_;
goto v_resetjp_993_;
}
else
{
lean_inc(v_gate_991_);
lean_dec(v_lhs_981_);
v___x_994_ = lean_box(0);
v_isShared_995_ = v_isSharedCheck_1014_;
goto v_resetjp_993_;
}
v_resetjp_993_:
{
lean_object* v_gate_996_; uint8_t v_invert_997_; lean_object* v___x_999_; uint8_t v_isShared_1000_; uint8_t v_isSharedCheck_1013_; 
v_gate_996_ = lean_ctor_get(v_rhs_982_, 0);
v_invert_997_ = lean_ctor_get_uint8(v_rhs_982_, sizeof(void*)*1);
v_isSharedCheck_1013_ = !lean_is_exclusive(v_rhs_982_);
if (v_isSharedCheck_1013_ == 0)
{
v___x_999_ = v_rhs_982_;
v_isShared_1000_ = v_isSharedCheck_1013_;
goto v_resetjp_998_;
}
else
{
lean_inc(v_gate_996_);
lean_dec(v_rhs_982_);
v___x_999_ = lean_box(0);
v_isShared_1000_ = v_isSharedCheck_1013_;
goto v_resetjp_998_;
}
v_resetjp_998_:
{
lean_object* v___x_1002_; 
if (v_isShared_1000_ == 0)
{
lean_ctor_set(v___x_999_, 0, v_gate_986_);
v___x_1002_ = v___x_999_;
goto v_reusejp_1001_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v_gate_986_);
v___x_1002_ = v_reuseFailAlloc_1012_;
goto v_reusejp_1001_;
}
v_reusejp_1001_:
{
lean_object* v___x_1004_; 
lean_ctor_set_uint8(v___x_1002_, sizeof(void*)*1, v_invert_987_);
if (v_isShared_995_ == 0)
{
v___x_1004_ = v___x_994_;
goto v_reusejp_1003_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v_gate_991_);
lean_ctor_set_uint8(v_reuseFailAlloc_1011_, sizeof(void*)*1, v_invert_992_);
v___x_1004_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1003_;
}
v_reusejp_1003_:
{
lean_object* v___x_1006_; 
if (v_isShared_990_ == 0)
{
lean_ctor_set(v___x_989_, 0, v_gate_996_);
v___x_1006_ = v___x_989_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v_gate_996_);
v___x_1006_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
lean_object* v___x_1008_; 
lean_ctor_set_uint8(v___x_1006_, sizeof(void*)*1, v_invert_997_);
if (v_isShared_985_ == 0)
{
lean_ctor_set(v___x_984_, 2, v___x_1006_);
lean_ctor_set(v___x_984_, 1, v___x_1004_);
lean_ctor_set(v___x_984_, 0, v___x_1002_);
v___x_1008_ = v___x_984_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1009_; 
v_reuseFailAlloc_1009_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1009_, 0, v___x_1002_);
lean_ctor_set(v_reuseFailAlloc_1009_, 1, v___x_1004_);
lean_ctor_set(v_reuseFailAlloc_1009_, 2, v___x_1006_);
v___x_1008_ = v_reuseFailAlloc_1009_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
return v___x_1008_;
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
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_TernaryInput_cast(lean_object* v_00_u03b1_1017_, lean_object* v_inst_1018_, lean_object* v_inst_1019_, lean_object* v_aig1_1020_, lean_object* v_aig2_1021_, lean_object* v_input_1022_, lean_object* v_h_1023_){
_start:
{
lean_object* v_discr_1024_; lean_object* v_lhs_1025_; lean_object* v_rhs_1026_; lean_object* v___x_1028_; uint8_t v_isShared_1029_; uint8_t v_isSharedCheck_1060_; 
v_discr_1024_ = lean_ctor_get(v_input_1022_, 0);
v_lhs_1025_ = lean_ctor_get(v_input_1022_, 1);
v_rhs_1026_ = lean_ctor_get(v_input_1022_, 2);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_input_1022_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1028_ = v_input_1022_;
v_isShared_1029_ = v_isSharedCheck_1060_;
goto v_resetjp_1027_;
}
else
{
lean_inc(v_rhs_1026_);
lean_inc(v_lhs_1025_);
lean_inc(v_discr_1024_);
lean_dec(v_input_1022_);
v___x_1028_ = lean_box(0);
v_isShared_1029_ = v_isSharedCheck_1060_;
goto v_resetjp_1027_;
}
v_resetjp_1027_:
{
lean_object* v_gate_1030_; uint8_t v_invert_1031_; lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1059_; 
v_gate_1030_ = lean_ctor_get(v_discr_1024_, 0);
v_invert_1031_ = lean_ctor_get_uint8(v_discr_1024_, sizeof(void*)*1);
v_isSharedCheck_1059_ = !lean_is_exclusive(v_discr_1024_);
if (v_isSharedCheck_1059_ == 0)
{
v___x_1033_ = v_discr_1024_;
v_isShared_1034_ = v_isSharedCheck_1059_;
goto v_resetjp_1032_;
}
else
{
lean_inc(v_gate_1030_);
lean_dec(v_discr_1024_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1059_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
lean_object* v_gate_1035_; uint8_t v_invert_1036_; lean_object* v___x_1038_; uint8_t v_isShared_1039_; uint8_t v_isSharedCheck_1058_; 
v_gate_1035_ = lean_ctor_get(v_lhs_1025_, 0);
v_invert_1036_ = lean_ctor_get_uint8(v_lhs_1025_, sizeof(void*)*1);
v_isSharedCheck_1058_ = !lean_is_exclusive(v_lhs_1025_);
if (v_isSharedCheck_1058_ == 0)
{
v___x_1038_ = v_lhs_1025_;
v_isShared_1039_ = v_isSharedCheck_1058_;
goto v_resetjp_1037_;
}
else
{
lean_inc(v_gate_1035_);
lean_dec(v_lhs_1025_);
v___x_1038_ = lean_box(0);
v_isShared_1039_ = v_isSharedCheck_1058_;
goto v_resetjp_1037_;
}
v_resetjp_1037_:
{
lean_object* v_gate_1040_; uint8_t v_invert_1041_; lean_object* v___x_1043_; uint8_t v_isShared_1044_; uint8_t v_isSharedCheck_1057_; 
v_gate_1040_ = lean_ctor_get(v_rhs_1026_, 0);
v_invert_1041_ = lean_ctor_get_uint8(v_rhs_1026_, sizeof(void*)*1);
v_isSharedCheck_1057_ = !lean_is_exclusive(v_rhs_1026_);
if (v_isSharedCheck_1057_ == 0)
{
v___x_1043_ = v_rhs_1026_;
v_isShared_1044_ = v_isSharedCheck_1057_;
goto v_resetjp_1042_;
}
else
{
lean_inc(v_gate_1040_);
lean_dec(v_rhs_1026_);
v___x_1043_ = lean_box(0);
v_isShared_1044_ = v_isSharedCheck_1057_;
goto v_resetjp_1042_;
}
v_resetjp_1042_:
{
lean_object* v___x_1046_; 
if (v_isShared_1044_ == 0)
{
lean_ctor_set(v___x_1043_, 0, v_gate_1030_);
v___x_1046_ = v___x_1043_;
goto v_reusejp_1045_;
}
else
{
lean_object* v_reuseFailAlloc_1056_; 
v_reuseFailAlloc_1056_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1056_, 0, v_gate_1030_);
v___x_1046_ = v_reuseFailAlloc_1056_;
goto v_reusejp_1045_;
}
v_reusejp_1045_:
{
lean_object* v___x_1048_; 
lean_ctor_set_uint8(v___x_1046_, sizeof(void*)*1, v_invert_1031_);
if (v_isShared_1039_ == 0)
{
v___x_1048_ = v___x_1038_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_gate_1035_);
lean_ctor_set_uint8(v_reuseFailAlloc_1055_, sizeof(void*)*1, v_invert_1036_);
v___x_1048_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
lean_object* v___x_1050_; 
if (v_isShared_1034_ == 0)
{
lean_ctor_set(v___x_1033_, 0, v_gate_1040_);
v___x_1050_ = v___x_1033_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v_gate_1040_);
v___x_1050_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
lean_object* v___x_1052_; 
lean_ctor_set_uint8(v___x_1050_, sizeof(void*)*1, v_invert_1041_);
if (v_isShared_1029_ == 0)
{
lean_ctor_set(v___x_1028_, 2, v___x_1050_);
lean_ctor_set(v___x_1028_, 1, v___x_1048_);
lean_ctor_set(v___x_1028_, 0, v___x_1046_);
v___x_1052_ = v___x_1028_;
goto v_reusejp_1051_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v___x_1046_);
lean_ctor_set(v_reuseFailAlloc_1053_, 1, v___x_1048_);
lean_ctor_set(v_reuseFailAlloc_1053_, 2, v___x_1050_);
v___x_1052_ = v_reuseFailAlloc_1053_;
goto v_reusejp_1051_;
}
v_reusejp_1051_:
{
return v___x_1052_;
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
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_TernaryInput_cast___boxed(lean_object* v_00_u03b1_1061_, lean_object* v_inst_1062_, lean_object* v_inst_1063_, lean_object* v_aig1_1064_, lean_object* v_aig2_1065_, lean_object* v_input_1066_, lean_object* v_h_1067_){
_start:
{
lean_object* v_res_1068_; 
v_res_1068_ = l_Std_Internal_Sat_AIG_TernaryInput_cast(v_00_u03b1_1061_, v_inst_1062_, v_inst_1063_, v_aig1_1064_, v_aig2_1065_, v_input_1066_, v_h_1067_);
lean_dec_ref(v_aig2_1065_);
lean_dec_ref(v_aig1_1064_);
lean_dec_ref(v_inst_1063_);
lean_dec_ref(v_inst_1062_);
return v_res_1068_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle(uint8_t v_isInv_1071_){
_start:
{
if (v_isInv_1071_ == 0)
{
lean_object* v___x_1072_; 
v___x_1072_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle___closed__0));
return v___x_1072_;
}
else
{
lean_object* v___x_1073_; 
v___x_1073_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle___closed__1));
return v___x_1073_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle___boxed(lean_object* v_isInv_1074_){
_start:
{
uint8_t v_isInv_boxed_1075_; lean_object* v_res_1076_; 
v_isInv_boxed_1075_ = lean_unbox(v_isInv_1074_);
v_res_1076_ = l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle(v_isInv_boxed_1075_);
return v_res_1076_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___redArg(lean_object* v_acc_1081_, lean_object* v_decls_1082_, lean_object* v_idx_1083_, lean_object* v_a_1084_){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___f_1087_; lean_object* v___f_1088_; uint8_t v___x_1089_; 
v___x_1085_ = lean_array_get_size(v_decls_1082_);
v___x_1086_ = lean_alloc_closure((void*)(l_instDecidableEqFin___boxed), 3, 1);
lean_closure_set(v___x_1086_, 0, v___x_1085_);
v___f_1087_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1087_, 0, v___x_1086_);
v___f_1088_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__0));
lean_inc(v_idx_1083_);
lean_inc_ref(v___f_1087_);
v___x_1089_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___f_1087_, v___f_1088_, v_a_1084_, v_idx_1083_);
if (v___x_1089_ == 0)
{
lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; 
v___x_1090_ = lean_box(0);
lean_inc(v_idx_1083_);
v___x_1091_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___f_1087_, v___f_1088_, v_a_1084_, v_idx_1083_, v___x_1090_);
v___x_1092_ = lean_array_fget_borrowed(v_decls_1082_, v_idx_1083_);
if (lean_obj_tag(v___x_1092_) == 2)
{
lean_object* v_l_1093_; lean_object* v_r_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___y_1098_; uint8_t v___y_1099_; uint8_t v___y_1100_; uint8_t v___y_1124_; lean_object* v___x_1130_; lean_object* v___x_1131_; uint8_t v___x_1132_; 
v_l_1093_ = lean_ctor_get(v___x_1092_, 0);
v_r_1094_ = lean_ctor_get(v___x_1092_, 1);
v___x_1095_ = lean_unsigned_to_nat(1u);
v___x_1096_ = lean_nat_shiftr(v_l_1093_, v___x_1095_);
v___x_1130_ = lean_nat_land(v___x_1095_, v_l_1093_);
v___x_1131_ = lean_unsigned_to_nat(0u);
v___x_1132_ = lean_nat_dec_eq(v___x_1130_, v___x_1131_);
lean_dec(v___x_1130_);
if (v___x_1132_ == 0)
{
uint8_t v___x_1133_; 
v___x_1133_ = 1;
v___y_1124_ = v___x_1133_;
goto v___jp_1123_;
}
else
{
v___y_1124_ = v___x_1089_;
goto v___jp_1123_;
}
v___jp_1097_:
{
lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v_fst_1120_; lean_object* v_snd_1121_; 
v___x_1101_ = l_Nat_reprFast(v_idx_1083_);
lean_dec(v_idx_1083_);
v___x_1102_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__1));
lean_inc_ref(v___x_1101_);
v___x_1103_ = lean_string_append(v___x_1101_, v___x_1102_);
v___x_1104_ = l_Nat_reprFast(v___x_1096_);
v___x_1105_ = lean_string_append(v___x_1103_, v___x_1104_);
lean_dec_ref(v___x_1104_);
v___x_1106_ = l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle(v___y_1099_);
v___x_1107_ = lean_string_append(v___x_1105_, v___x_1106_);
lean_dec_ref(v___x_1106_);
v___x_1108_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__2));
v___x_1109_ = lean_string_append(v___x_1107_, v___x_1108_);
v___x_1110_ = lean_string_append(v___x_1109_, v___x_1101_);
lean_dec_ref(v___x_1101_);
v___x_1111_ = lean_string_append(v___x_1110_, v___x_1102_);
v___x_1112_ = l_Nat_reprFast(v___y_1098_);
v___x_1113_ = lean_string_append(v___x_1111_, v___x_1112_);
lean_dec_ref(v___x_1112_);
v___x_1114_ = l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle(v___y_1100_);
v___x_1115_ = lean_string_append(v___x_1113_, v___x_1114_);
lean_dec_ref(v___x_1114_);
v___x_1116_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__3));
v___x_1117_ = lean_string_append(v___x_1115_, v___x_1116_);
v___x_1118_ = lean_string_append(v_acc_1081_, v___x_1117_);
lean_dec_ref(v___x_1117_);
v___x_1119_ = l_Std_Internal_Sat_AIG_toGraphviz_go___redArg(v___x_1118_, v_decls_1082_, v___x_1096_, v___x_1091_);
v_fst_1120_ = lean_ctor_get(v___x_1119_, 0);
lean_inc(v_fst_1120_);
v_snd_1121_ = lean_ctor_get(v___x_1119_, 1);
lean_inc(v_snd_1121_);
lean_dec_ref(v___x_1119_);
v_acc_1081_ = v_fst_1120_;
v_idx_1083_ = v___y_1098_;
v_a_1084_ = v_snd_1121_;
goto _start;
}
v___jp_1123_:
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; uint8_t v___x_1128_; 
v___x_1125_ = lean_nat_shiftr(v_r_1094_, v___x_1095_);
v___x_1126_ = lean_nat_land(v___x_1095_, v_r_1094_);
v___x_1127_ = lean_unsigned_to_nat(0u);
v___x_1128_ = lean_nat_dec_eq(v___x_1126_, v___x_1127_);
lean_dec(v___x_1126_);
if (v___x_1128_ == 0)
{
uint8_t v___x_1129_; 
v___x_1129_ = 1;
v___y_1098_ = v___x_1125_;
v___y_1099_ = v___y_1124_;
v___y_1100_ = v___x_1129_;
goto v___jp_1097_;
}
else
{
v___y_1098_ = v___x_1125_;
v___y_1099_ = v___y_1124_;
v___y_1100_ = v___x_1089_;
goto v___jp_1097_;
}
}
}
else
{
lean_object* v___x_1134_; 
lean_dec(v_idx_1083_);
v___x_1134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1134_, 0, v_acc_1081_);
lean_ctor_set(v___x_1134_, 1, v___x_1091_);
return v___x_1134_;
}
}
else
{
lean_object* v___x_1135_; 
lean_dec_ref(v___f_1087_);
lean_dec(v_idx_1083_);
v___x_1135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1135_, 0, v_acc_1081_);
lean_ctor_set(v___x_1135_, 1, v_a_1084_);
return v___x_1135_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___boxed(lean_object* v_acc_1136_, lean_object* v_decls_1137_, lean_object* v_idx_1138_, lean_object* v_a_1139_){
_start:
{
lean_object* v_res_1140_; 
v_res_1140_ = l_Std_Internal_Sat_AIG_toGraphviz_go___redArg(v_acc_1136_, v_decls_1137_, v_idx_1138_, v_a_1139_);
lean_dec_ref(v_decls_1137_);
return v_res_1140_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go(lean_object* v_00_u03b1_1141_, lean_object* v_inst_1142_, lean_object* v_inst_1143_, lean_object* v_inst_1144_, lean_object* v_acc_1145_, lean_object* v_decls_1146_, lean_object* v_hinv_1147_, lean_object* v_idx_1148_, lean_object* v_hidx_1149_, lean_object* v_a_1150_){
_start:
{
lean_object* v___x_1151_; 
v___x_1151_ = l_Std_Internal_Sat_AIG_toGraphviz_go___redArg(v_acc_1145_, v_decls_1146_, v_idx_1148_, v_a_1150_);
return v___x_1151_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___boxed(lean_object* v_00_u03b1_1152_, lean_object* v_inst_1153_, lean_object* v_inst_1154_, lean_object* v_inst_1155_, lean_object* v_acc_1156_, lean_object* v_decls_1157_, lean_object* v_hinv_1158_, lean_object* v_idx_1159_, lean_object* v_hidx_1160_, lean_object* v_a_1161_){
_start:
{
lean_object* v_res_1162_; 
v_res_1162_ = l_Std_Internal_Sat_AIG_toGraphviz_go(v_00_u03b1_1152_, v_inst_1153_, v_inst_1154_, v_inst_1155_, v_acc_1156_, v_decls_1157_, v_hinv_1158_, v_idx_1159_, v_hidx_1160_, v_a_1161_);
lean_dec_ref(v_decls_1157_);
lean_dec_ref(v_inst_1155_);
lean_dec_ref(v_inst_1154_);
lean_dec_ref(v_inst_1153_);
return v_res_1162_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_Basic_0__Std_Internal_Sat_AIG_toGraphviz_go_match__1_splitter___redArg(lean_object* v_x_1163_, lean_object* v_h__1_1164_, lean_object* v_h__2_1165_, lean_object* v_h__3_1166_){
_start:
{
switch(lean_obj_tag(v_x_1163_))
{
case 0:
{
lean_object* v___x_1167_; 
lean_dec(v_h__3_1166_);
lean_dec(v_h__2_1165_);
v___x_1167_ = lean_apply_1(v_h__1_1164_, lean_box(0));
return v___x_1167_;
}
case 1:
{
lean_object* v_idx_1168_; lean_object* v___x_1169_; 
lean_dec(v_h__3_1166_);
lean_dec(v_h__1_1164_);
v_idx_1168_ = lean_ctor_get(v_x_1163_, 0);
lean_inc(v_idx_1168_);
lean_dec_ref_known(v_x_1163_, 1);
v___x_1169_ = lean_apply_2(v_h__2_1165_, v_idx_1168_, lean_box(0));
return v___x_1169_;
}
default: 
{
lean_object* v_l_1170_; lean_object* v_r_1171_; lean_object* v___x_1172_; 
lean_dec(v_h__2_1165_);
lean_dec(v_h__1_1164_);
v_l_1170_ = lean_ctor_get(v_x_1163_, 0);
lean_inc(v_l_1170_);
v_r_1171_ = lean_ctor_get(v_x_1163_, 1);
lean_inc(v_r_1171_);
lean_dec_ref_known(v_x_1163_, 2);
v___x_1172_ = lean_apply_3(v_h__3_1166_, v_l_1170_, v_r_1171_, lean_box(0));
return v___x_1172_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_Basic_0__Std_Internal_Sat_AIG_toGraphviz_go_match__1_splitter(lean_object* v_00_u03b1_1173_, lean_object* v_motive_1174_, lean_object* v_x_1175_, lean_object* v_h__1_1176_, lean_object* v_h__2_1177_, lean_object* v_h__3_1178_){
_start:
{
switch(lean_obj_tag(v_x_1175_))
{
case 0:
{
lean_object* v___x_1179_; 
lean_dec(v_h__3_1178_);
lean_dec(v_h__2_1177_);
v___x_1179_ = lean_apply_1(v_h__1_1176_, lean_box(0));
return v___x_1179_;
}
case 1:
{
lean_object* v_idx_1180_; lean_object* v___x_1181_; 
lean_dec(v_h__3_1178_);
lean_dec(v_h__1_1176_);
v_idx_1180_ = lean_ctor_get(v_x_1175_, 0);
lean_inc(v_idx_1180_);
lean_dec_ref_known(v_x_1175_, 1);
v___x_1181_ = lean_apply_2(v_h__2_1177_, v_idx_1180_, lean_box(0));
return v___x_1181_;
}
default: 
{
lean_object* v_l_1182_; lean_object* v_r_1183_; lean_object* v___x_1184_; 
lean_dec(v_h__2_1177_);
lean_dec(v_h__1_1176_);
v_l_1182_ = lean_ctor_get(v_x_1175_, 0);
lean_inc(v_l_1182_);
v_r_1183_ = lean_ctor_get(v_x_1175_, 1);
lean_inc(v_r_1183_);
lean_dec_ref_known(v_x_1175_, 2);
v___x_1184_ = lean_apply_3(v_h__3_1178_, v_l_1182_, v_r_1183_, lean_box(0));
return v___x_1184_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg(lean_object* v_inst_1190_, lean_object* v_decls_1191_, lean_object* v_idx_1192_){
_start:
{
lean_object* v___x_1193_; 
v___x_1193_ = lean_array_fget_borrowed(v_decls_1191_, v_idx_1192_);
switch(lean_obj_tag(v___x_1193_))
{
case 0:
{
lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; 
lean_dec_ref(v_inst_1190_);
v___x_1194_ = l_Nat_reprFast(v_idx_1192_);
v___x_1195_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__0));
v___x_1196_ = lean_string_append(v___x_1194_, v___x_1195_);
v___x_1197_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__1));
v___x_1198_ = lean_string_append(v___x_1196_, v___x_1197_);
v___x_1199_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__2));
v___x_1200_ = lean_string_append(v___x_1198_, v___x_1199_);
return v___x_1200_;
}
case 1:
{
lean_object* v_idx_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; 
v_idx_1201_ = lean_ctor_get(v___x_1193_, 0);
v___x_1202_ = l_Nat_reprFast(v_idx_1192_);
v___x_1203_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__0));
v___x_1204_ = lean_string_append(v___x_1202_, v___x_1203_);
lean_inc(v_idx_1201_);
v___x_1205_ = lean_apply_1(v_inst_1190_, v_idx_1201_);
v___x_1206_ = lean_string_append(v___x_1204_, v___x_1205_);
lean_dec_ref(v___x_1205_);
v___x_1207_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__3));
v___x_1208_ = lean_string_append(v___x_1206_, v___x_1207_);
return v___x_1208_;
}
default: 
{
lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; 
lean_dec_ref(v_inst_1190_);
v___x_1209_ = l_Nat_reprFast(v_idx_1192_);
v___x_1210_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__0));
lean_inc_ref(v___x_1209_);
v___x_1211_ = lean_string_append(v___x_1209_, v___x_1210_);
v___x_1212_ = lean_string_append(v___x_1211_, v___x_1209_);
lean_dec_ref(v___x_1209_);
v___x_1213_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__4));
v___x_1214_ = lean_string_append(v___x_1212_, v___x_1213_);
return v___x_1214_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___boxed(lean_object* v_inst_1215_, lean_object* v_decls_1216_, lean_object* v_idx_1217_){
_start:
{
lean_object* v_res_1218_; 
v_res_1218_ = l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg(v_inst_1215_, v_decls_1216_, v_idx_1217_);
lean_dec(v_idx_1217_);
lean_dec_ref(v_decls_1216_);
return v_res_1218_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString(lean_object* v_00_u03b1_1219_, lean_object* v_inst_1220_, lean_object* v_inst_1221_, lean_object* v_inst_1222_, lean_object* v_decls_1223_, lean_object* v_idx_1224_){
_start:
{
lean_object* v___x_1225_; 
v___x_1225_ = l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg(v_inst_1221_, v_decls_1223_, v_idx_1224_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___boxed(lean_object* v_00_u03b1_1226_, lean_object* v_inst_1227_, lean_object* v_inst_1228_, lean_object* v_inst_1229_, lean_object* v_decls_1230_, lean_object* v_idx_1231_){
_start:
{
lean_object* v_res_1232_; 
v_res_1232_ = l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString(v_00_u03b1_1226_, v_inst_1227_, v_inst_1228_, v_inst_1229_, v_decls_1230_, v_idx_1231_);
lean_dec(v_idx_1231_);
lean_dec_ref(v_decls_1230_);
lean_dec_ref(v_inst_1229_);
lean_dec_ref(v_inst_1227_);
return v_res_1232_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__0(lean_object* v_inst_1233_, lean_object* v_decls_1234_, lean_object* v_x1_1235_, lean_object* v_x2_1236_, lean_object* v_x3_1237_){
_start:
{
lean_object* v___x_1238_; lean_object* v___x_1239_; 
v___x_1238_ = l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg(v_inst_1233_, v_decls_1234_, v_x2_1236_);
v___x_1239_ = lean_string_append(v_x1_1235_, v___x_1238_);
lean_dec_ref(v___x_1238_);
return v___x_1239_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__0___boxed(lean_object* v_inst_1240_, lean_object* v_decls_1241_, lean_object* v_x1_1242_, lean_object* v_x2_1243_, lean_object* v_x3_1244_){
_start:
{
lean_object* v_res_1245_; 
v_res_1245_ = l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__0(v_inst_1240_, v_decls_1241_, v_x1_1242_, v_x2_1243_, v_x3_1244_);
lean_dec(v_x2_1243_);
lean_dec_ref(v_decls_1241_);
return v_res_1245_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__1(lean_object* v___x_1246_, lean_object* v___f_1247_, lean_object* v_acc_1248_, lean_object* v_l_1249_){
_start:
{
lean_object* v___x_1250_; 
v___x_1250_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_1246_, v___f_1247_, v_acc_1248_, v_l_1249_);
return v___x_1250_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__1(void){
_start:
{
lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; 
v___x_1252_ = lean_box(0);
v___x_1253_ = lean_unsigned_to_nat(16u);
v___x_1254_ = lean_mk_array(v___x_1253_, v___x_1252_);
return v___x_1254_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__2(void){
_start:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; 
v___x_1255_ = lean_obj_once(&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__1, &l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__1_once, _init_l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__1);
v___x_1256_ = lean_unsigned_to_nat(0u);
v___x_1257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1257_, 0, v___x_1256_);
lean_ctor_set(v___x_1257_, 1, v___x_1255_);
return v___x_1257_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg(lean_object* v_inst_1279_, lean_object* v_entry_1280_){
_start:
{
lean_object* v_aig_1281_; lean_object* v_ref_1282_; lean_object* v_decls_1283_; lean_object* v_gate_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v_fst_1289_; lean_object* v_snd_1290_; lean_object* v___y_1292_; lean_object* v___x_1298_; lean_object* v_buckets_1299_; lean_object* v___x_1300_; uint8_t v___x_1301_; 
v_aig_1281_ = lean_ctor_get(v_entry_1280_, 0);
lean_inc_ref(v_aig_1281_);
v_ref_1282_ = lean_ctor_get(v_entry_1280_, 1);
lean_inc_ref(v_ref_1282_);
lean_dec_ref(v_entry_1280_);
v_decls_1283_ = lean_ctor_get(v_aig_1281_, 0);
lean_inc_ref(v_decls_1283_);
lean_dec_ref(v_aig_1281_);
v_gate_1284_ = lean_ctor_get(v_ref_1282_, 0);
lean_inc(v_gate_1284_);
lean_dec_ref(v_ref_1282_);
v___x_1285_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__0));
v___x_1286_ = lean_unsigned_to_nat(0u);
v___x_1287_ = lean_obj_once(&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__2, &l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__2_once, _init_l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__2);
v___x_1288_ = l_Std_Internal_Sat_AIG_toGraphviz_go___redArg(v___x_1285_, v_decls_1283_, v_gate_1284_, v___x_1287_);
v_fst_1289_ = lean_ctor_get(v___x_1288_, 0);
lean_inc(v_fst_1289_);
v_snd_1290_ = lean_ctor_get(v___x_1288_, 1);
lean_inc(v_snd_1290_);
lean_dec_ref(v___x_1288_);
v___x_1298_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__14));
v_buckets_1299_ = lean_ctor_get(v_snd_1290_, 1);
lean_inc_ref(v_buckets_1299_);
lean_dec(v_snd_1290_);
v___x_1300_ = lean_array_get_size(v_buckets_1299_);
v___x_1301_ = lean_nat_dec_lt(v___x_1286_, v___x_1300_);
if (v___x_1301_ == 0)
{
lean_dec_ref(v_buckets_1299_);
lean_dec_ref(v_decls_1283_);
lean_dec_ref(v_inst_1279_);
v___y_1292_ = v___x_1285_;
goto v___jp_1291_;
}
else
{
lean_object* v___f_1302_; lean_object* v___f_1303_; size_t v___x_1304_; size_t v___x_1305_; lean_object* v___x_1306_; 
v___f_1302_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_1302_, 0, v_inst_1279_);
lean_closure_set(v___f_1302_, 1, v_decls_1283_);
v___f_1303_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__1), 4, 2);
lean_closure_set(v___f_1303_, 0, v___x_1298_);
lean_closure_set(v___f_1303_, 1, v___f_1302_);
v___x_1304_ = ((size_t)0ULL);
v___x_1305_ = lean_usize_of_nat(v___x_1300_);
v___x_1306_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1298_, v___f_1303_, v_buckets_1299_, v___x_1304_, v___x_1305_, v___x_1285_);
v___y_1292_ = v___x_1306_;
goto v___jp_1291_;
}
v___jp_1291_:
{
lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1293_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__3));
v___x_1294_ = lean_string_append(v___x_1293_, v___y_1292_);
lean_dec_ref(v___y_1292_);
v___x_1295_ = lean_string_append(v___x_1294_, v_fst_1289_);
lean_dec(v_fst_1289_);
v___x_1296_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__4));
v___x_1297_ = lean_string_append(v___x_1295_, v___x_1296_);
return v___x_1297_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz(lean_object* v_00_u03b1_1307_, lean_object* v_inst_1308_, lean_object* v_inst_1309_, lean_object* v_inst_1310_, lean_object* v_entry_1311_){
_start:
{
lean_object* v___x_1312_; 
v___x_1312_ = l_Std_Internal_Sat_AIG_toGraphviz___redArg(v_inst_1309_, v_entry_1311_);
return v___x_1312_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___boxed(lean_object* v_00_u03b1_1313_, lean_object* v_inst_1314_, lean_object* v_inst_1315_, lean_object* v_inst_1316_, lean_object* v_entry_1317_){
_start:
{
lean_object* v_res_1318_; 
v_res_1318_ = l_Std_Internal_Sat_AIG_toGraphviz(v_00_u03b1_1313_, v_inst_1314_, v_inst_1315_, v_inst_1316_, v_entry_1317_);
lean_dec_ref(v_inst_1316_);
lean_dec_ref(v_inst_1314_);
return v_res_1318_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_denote_go___redArg(lean_object* v_x_1319_, lean_object* v_decls_1320_, lean_object* v_assign_1321_){
_start:
{
lean_object* v___x_1322_; 
v___x_1322_ = lean_array_fget_borrowed(v_decls_1320_, v_x_1319_);
switch(lean_obj_tag(v___x_1322_))
{
case 0:
{
uint8_t v___x_1323_; 
lean_dec_ref(v_assign_1321_);
v___x_1323_ = 0;
return v___x_1323_;
}
case 1:
{
lean_object* v_idx_1324_; lean_object* v___x_1325_; uint8_t v___x_1326_; 
v_idx_1324_ = lean_ctor_get(v___x_1322_, 0);
lean_inc(v_idx_1324_);
v___x_1325_ = lean_apply_1(v_assign_1321_, v_idx_1324_);
v___x_1326_ = lean_unbox(v___x_1325_);
return v___x_1326_;
}
default: 
{
lean_object* v_l_1327_; lean_object* v_r_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; uint8_t v_lval_1331_; lean_object* v___x_1332_; uint8_t v_rval_1333_; uint8_t v___y_1335_; lean_object* v___x_1340_; lean_object* v___x_1341_; uint8_t v___x_1342_; 
v_l_1327_ = lean_ctor_get(v___x_1322_, 0);
v_r_1328_ = lean_ctor_get(v___x_1322_, 1);
v___x_1329_ = lean_unsigned_to_nat(1u);
v___x_1330_ = lean_nat_shiftr(v_l_1327_, v___x_1329_);
lean_inc_ref(v_assign_1321_);
v_lval_1331_ = l_Std_Internal_Sat_AIG_denote_go___redArg(v___x_1330_, v_decls_1320_, v_assign_1321_);
lean_dec(v___x_1330_);
v___x_1332_ = lean_nat_shiftr(v_r_1328_, v___x_1329_);
v_rval_1333_ = l_Std_Internal_Sat_AIG_denote_go___redArg(v___x_1332_, v_decls_1320_, v_assign_1321_);
lean_dec(v___x_1332_);
v___x_1340_ = lean_nat_land(v___x_1329_, v_l_1327_);
v___x_1341_ = lean_unsigned_to_nat(0u);
v___x_1342_ = lean_nat_dec_eq(v___x_1340_, v___x_1341_);
lean_dec(v___x_1340_);
if (v___x_1342_ == 0)
{
if (v_lval_1331_ == 0)
{
v___y_1335_ = v_lval_1331_;
goto v___jp_1334_;
}
else
{
return v___x_1342_;
}
}
else
{
if (v_lval_1331_ == 0)
{
return v_lval_1331_;
}
else
{
uint8_t v___x_1343_; 
v___x_1343_ = 0;
v___y_1335_ = v___x_1343_;
goto v___jp_1334_;
}
}
v___jp_1334_:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; uint8_t v___x_1338_; 
v___x_1336_ = lean_nat_land(v___x_1329_, v_r_1328_);
v___x_1337_ = lean_unsigned_to_nat(0u);
v___x_1338_ = lean_nat_dec_eq(v___x_1336_, v___x_1337_);
lean_dec(v___x_1336_);
if (v___x_1338_ == 0)
{
if (v_rval_1333_ == 0)
{
uint8_t v___x_1339_; 
v___x_1339_ = 1;
return v___x_1339_;
}
else
{
return v___y_1335_;
}
}
else
{
if (v_rval_1333_ == 0)
{
return v___y_1335_;
}
else
{
return v_rval_1333_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_denote_go___redArg___boxed(lean_object* v_x_1344_, lean_object* v_decls_1345_, lean_object* v_assign_1346_){
_start:
{
uint8_t v_res_1347_; lean_object* v_r_1348_; 
v_res_1347_ = l_Std_Internal_Sat_AIG_denote_go___redArg(v_x_1344_, v_decls_1345_, v_assign_1346_);
lean_dec_ref(v_decls_1345_);
lean_dec(v_x_1344_);
v_r_1348_ = lean_box(v_res_1347_);
return v_r_1348_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_denote_go(lean_object* v_00_u03b1_1349_, lean_object* v_x_1350_, lean_object* v_decls_1351_, lean_object* v_assign_1352_, lean_object* v_h1_1353_, lean_object* v_h2_1354_){
_start:
{
uint8_t v___x_1355_; 
v___x_1355_ = l_Std_Internal_Sat_AIG_denote_go___redArg(v_x_1350_, v_decls_1351_, v_assign_1352_);
return v___x_1355_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_denote_go___boxed(lean_object* v_00_u03b1_1356_, lean_object* v_x_1357_, lean_object* v_decls_1358_, lean_object* v_assign_1359_, lean_object* v_h1_1360_, lean_object* v_h2_1361_){
_start:
{
uint8_t v_res_1362_; lean_object* v_r_1363_; 
v_res_1362_ = l_Std_Internal_Sat_AIG_denote_go(v_00_u03b1_1356_, v_x_1357_, v_decls_1358_, v_assign_1359_, v_h1_1360_, v_h2_1361_);
lean_dec_ref(v_decls_1358_);
lean_dec(v_x_1357_);
v_r_1363_ = lean_box(v_res_1362_);
return v_r_1363_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_denote___redArg(lean_object* v_assign_1364_, lean_object* v_entry_1365_){
_start:
{
lean_object* v_ref_1366_; lean_object* v_aig_1367_; lean_object* v_gate_1368_; uint8_t v_invert_1369_; lean_object* v_decls_1370_; uint8_t v___x_1371_; 
v_ref_1366_ = lean_ctor_get(v_entry_1365_, 1);
v_aig_1367_ = lean_ctor_get(v_entry_1365_, 0);
v_gate_1368_ = lean_ctor_get(v_ref_1366_, 0);
v_invert_1369_ = lean_ctor_get_uint8(v_ref_1366_, sizeof(void*)*1);
v_decls_1370_ = lean_ctor_get(v_aig_1367_, 0);
v___x_1371_ = l_Std_Internal_Sat_AIG_denote_go___redArg(v_gate_1368_, v_decls_1370_, v_assign_1364_);
if (v_invert_1369_ == 0)
{
return v___x_1371_;
}
else
{
if (v___x_1371_ == 0)
{
return v_invert_1369_;
}
else
{
uint8_t v___x_1372_; 
v___x_1372_ = 0;
return v___x_1372_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_denote___redArg___boxed(lean_object* v_assign_1373_, lean_object* v_entry_1374_){
_start:
{
uint8_t v_res_1375_; lean_object* v_r_1376_; 
v_res_1375_ = l_Std_Internal_Sat_AIG_denote___redArg(v_assign_1373_, v_entry_1374_);
lean_dec_ref(v_entry_1374_);
v_r_1376_ = lean_box(v_res_1375_);
return v_r_1376_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_denote(lean_object* v_00_u03b1_1377_, lean_object* v_inst_1378_, lean_object* v_inst_1379_, lean_object* v_assign_1380_, lean_object* v_entry_1381_){
_start:
{
uint8_t v___x_1382_; 
v___x_1382_ = l_Std_Internal_Sat_AIG_denote___redArg(v_assign_1380_, v_entry_1381_);
return v___x_1382_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_denote___boxed(lean_object* v_00_u03b1_1383_, lean_object* v_inst_1384_, lean_object* v_inst_1385_, lean_object* v_assign_1386_, lean_object* v_entry_1387_){
_start:
{
uint8_t v_res_1388_; lean_object* v_r_1389_; 
v_res_1388_ = l_Std_Internal_Sat_AIG_denote(v_00_u03b1_1383_, v_inst_1384_, v_inst_1385_, v_assign_1386_, v_entry_1387_);
lean_dec_ref(v_entry_1387_);
lean_dec_ref(v_inst_1385_);
lean_dec_ref(v_inst_1384_);
v_r_1389_ = lean_box(v_res_1388_);
return v_r_1389_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4(void){
_start:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; 
v___x_1472_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__3));
v___x_1473_ = l_String_toRawSubstring_x27(v___x_1472_);
return v___x_1473_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1(lean_object* v_x_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_){
_start:
{
lean_object* v___x_1496_; uint8_t v___x_1497_; 
v___x_1496_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
lean_inc(v_x_1493_);
v___x_1497_ = l_Lean_Syntax_isOfKind(v_x_1493_, v___x_1496_);
if (v___x_1497_ == 0)
{
lean_object* v___x_1498_; lean_object* v___x_1499_; 
lean_dec(v_x_1493_);
v___x_1498_ = lean_box(1);
v___x_1499_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1499_, 0, v___x_1498_);
lean_ctor_set(v___x_1499_, 1, v_a_1495_);
return v___x_1499_;
}
else
{
lean_object* v_quotContext_1500_; lean_object* v_currMacroScope_1501_; lean_object* v_ref_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; uint8_t v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; 
v_quotContext_1500_ = lean_ctor_get(v_a_1494_, 1);
v_currMacroScope_1501_ = lean_ctor_get(v_a_1494_, 2);
v_ref_1502_ = lean_ctor_get(v_a_1494_, 5);
v___x_1503_ = lean_unsigned_to_nat(1u);
v___x_1504_ = l_Lean_Syntax_getArg(v_x_1493_, v___x_1503_);
v___x_1505_ = lean_unsigned_to_nat(3u);
v___x_1506_ = l_Lean_Syntax_getArg(v_x_1493_, v___x_1505_);
lean_dec(v_x_1493_);
v___x_1507_ = 0;
v___x_1508_ = l_Lean_SourceInfo_fromRef(v_ref_1502_, v___x_1507_);
v___x_1509_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2));
v___x_1510_ = lean_obj_once(&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4, &l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4_once, _init_l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4);
v___x_1511_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__5));
lean_inc(v_currMacroScope_1501_);
lean_inc(v_quotContext_1500_);
v___x_1512_ = l_Lean_addMacroScope(v_quotContext_1500_, v___x_1511_, v_currMacroScope_1501_);
v___x_1513_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__10));
lean_inc_n(v___x_1508_, 2);
v___x_1514_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1514_, 0, v___x_1508_);
lean_ctor_set(v___x_1514_, 1, v___x_1510_);
lean_ctor_set(v___x_1514_, 2, v___x_1512_);
lean_ctor_set(v___x_1514_, 3, v___x_1513_);
v___x_1515_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__9));
v___x_1516_ = l_Lean_Syntax_node2(v___x_1508_, v___x_1515_, v___x_1506_, v___x_1504_);
v___x_1517_ = l_Lean_Syntax_node2(v___x_1508_, v___x_1509_, v___x_1514_, v___x_1516_);
v___x_1518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1518_, 0, v___x_1517_);
lean_ctor_set(v___x_1518_, 1, v_a_1495_);
return v___x_1518_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___boxed(lean_object* v_x_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_){
_start:
{
lean_object* v_res_1522_; 
v_res_1522_ = l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1(v_x_1519_, v_a_1520_, v_a_1521_);
lean_dec_ref(v_a_1520_);
return v_res_1522_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__7(void){
_start:
{
lean_object* v___x_1539_; lean_object* v___x_1540_; 
v___x_1539_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__0));
v___x_1540_ = l_String_toRawSubstring_x27(v___x_1539_);
return v___x_1540_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__12(void){
_start:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1552_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__11));
v___x_1553_ = l_String_toRawSubstring_x27(v___x_1552_);
return v___x_1553_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1(lean_object* v_x_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_){
_start:
{
lean_object* v___x_1581_; uint8_t v___x_1582_; 
v___x_1581_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1));
lean_inc(v_x_1578_);
v___x_1582_ = l_Lean_Syntax_isOfKind(v_x_1578_, v___x_1581_);
if (v___x_1582_ == 0)
{
lean_object* v___x_1583_; lean_object* v___x_1584_; 
lean_dec(v_x_1578_);
v___x_1583_ = lean_box(1);
v___x_1584_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1584_, 0, v___x_1583_);
lean_ctor_set(v___x_1584_, 1, v_a_1580_);
return v___x_1584_;
}
else
{
lean_object* v_quotContext_1585_; lean_object* v_currMacroScope_1586_; lean_object* v_ref_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; uint8_t v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; 
v_quotContext_1585_ = lean_ctor_get(v_a_1579_, 1);
v_currMacroScope_1586_ = lean_ctor_get(v_a_1579_, 2);
v_ref_1587_ = lean_ctor_get(v_a_1579_, 5);
v___x_1588_ = lean_unsigned_to_nat(1u);
v___x_1589_ = l_Lean_Syntax_getArg(v_x_1578_, v___x_1588_);
v___x_1590_ = lean_unsigned_to_nat(3u);
v___x_1591_ = l_Lean_Syntax_getArg(v_x_1578_, v___x_1590_);
v___x_1592_ = lean_unsigned_to_nat(5u);
v___x_1593_ = l_Lean_Syntax_getArg(v_x_1578_, v___x_1592_);
lean_dec(v_x_1578_);
v___x_1594_ = 0;
v___x_1595_ = l_Lean_SourceInfo_fromRef(v_ref_1587_, v___x_1594_);
v___x_1596_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2));
v___x_1597_ = lean_obj_once(&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4, &l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4_once, _init_l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4);
v___x_1598_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__5));
lean_inc_n(v_currMacroScope_1586_, 3);
lean_inc_n(v_quotContext_1585_, 3);
v___x_1599_ = l_Lean_addMacroScope(v_quotContext_1585_, v___x_1598_, v_currMacroScope_1586_);
v___x_1600_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__10));
lean_inc_n(v___x_1595_, 11);
v___x_1601_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1601_, 0, v___x_1595_);
lean_ctor_set(v___x_1601_, 1, v___x_1597_);
lean_ctor_set(v___x_1601_, 2, v___x_1599_);
lean_ctor_set(v___x_1601_, 3, v___x_1600_);
v___x_1602_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__9));
v___x_1603_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__1));
v___x_1604_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__3));
v___x_1605_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__4));
v___x_1606_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1595_);
lean_ctor_set(v___x_1606_, 1, v___x_1605_);
v___x_1607_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__6));
v___x_1608_ = lean_obj_once(&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__7, &l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__7_once, _init_l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__7);
v___x_1609_ = lean_box(0);
v___x_1610_ = l_Lean_addMacroScope(v_quotContext_1585_, v___x_1609_, v_currMacroScope_1586_);
v___x_1611_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__10));
v___x_1612_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1612_, 0, v___x_1595_);
lean_ctor_set(v___x_1612_, 1, v___x_1608_);
lean_ctor_set(v___x_1612_, 2, v___x_1610_);
lean_ctor_set(v___x_1612_, 3, v___x_1611_);
v___x_1613_ = l_Lean_Syntax_node1(v___x_1595_, v___x_1607_, v___x_1612_);
v___x_1614_ = l_Lean_Syntax_node2(v___x_1595_, v___x_1604_, v___x_1606_, v___x_1613_);
v___x_1615_ = lean_obj_once(&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__12, &l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__12_once, _init_l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__12);
v___x_1616_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__15));
v___x_1617_ = l_Lean_addMacroScope(v_quotContext_1585_, v___x_1616_, v_currMacroScope_1586_);
v___x_1618_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__20));
v___x_1619_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1619_, 0, v___x_1595_);
lean_ctor_set(v___x_1619_, 1, v___x_1615_);
lean_ctor_set(v___x_1619_, 2, v___x_1617_);
lean_ctor_set(v___x_1619_, 3, v___x_1618_);
v___x_1620_ = l_Lean_Syntax_node2(v___x_1595_, v___x_1602_, v___x_1589_, v___x_1591_);
v___x_1621_ = l_Lean_Syntax_node2(v___x_1595_, v___x_1596_, v___x_1619_, v___x_1620_);
v___x_1622_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__21));
v___x_1623_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1623_, 0, v___x_1595_);
lean_ctor_set(v___x_1623_, 1, v___x_1622_);
v___x_1624_ = l_Lean_Syntax_node3(v___x_1595_, v___x_1603_, v___x_1614_, v___x_1621_, v___x_1623_);
v___x_1625_ = l_Lean_Syntax_node2(v___x_1595_, v___x_1602_, v___x_1593_, v___x_1624_);
v___x_1626_ = l_Lean_Syntax_node2(v___x_1595_, v___x_1596_, v___x_1601_, v___x_1625_);
v___x_1627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1627_, 0, v___x_1626_);
lean_ctor_set(v___x_1627_, 1, v_a_1580_);
return v___x_1627_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___boxed(lean_object* v_x_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_){
_start:
{
lean_object* v_res_1631_; 
v_res_1631_ = l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1(v_x_1628_, v_a_1629_, v_a_1630_);
lean_dec_ref(v_a_1629_);
return v_res_1631_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_unexpandDenote(lean_object* v_x_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_){
_start:
{
lean_object* v___x_1689_; uint8_t v___x_1690_; 
v___x_1689_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2));
lean_inc(v_x_1686_);
v___x_1690_ = l_Lean_Syntax_isOfKind(v_x_1686_, v___x_1689_);
if (v___x_1690_ == 0)
{
lean_object* v___x_1691_; lean_object* v___x_1692_; 
lean_dec(v_x_1686_);
v___x_1691_ = lean_box(0);
v___x_1692_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1692_, 0, v___x_1691_);
lean_ctor_set(v___x_1692_, 1, v_a_1688_);
return v___x_1692_;
}
else
{
lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; uint8_t v___x_1696_; 
v___x_1693_ = lean_unsigned_to_nat(1u);
v___x_1694_ = l_Lean_Syntax_getArg(v_x_1686_, v___x_1693_);
lean_dec(v_x_1686_);
v___x_1695_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1694_);
v___x_1696_ = l_Lean_Syntax_matchesNull(v___x_1694_, v___x_1695_);
if (v___x_1696_ == 0)
{
lean_object* v___x_1697_; lean_object* v___x_1698_; 
lean_dec(v___x_1694_);
v___x_1697_ = lean_box(0);
v___x_1698_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1698_, 0, v___x_1697_);
lean_ctor_set(v___x_1698_, 1, v_a_1688_);
return v___x_1698_;
}
else
{
lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; uint8_t v___x_1702_; 
v___x_1699_ = lean_unsigned_to_nat(0u);
v___x_1700_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1699_);
v___x_1701_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__1));
lean_inc(v___x_1700_);
v___x_1702_ = l_Lean_Syntax_isOfKind(v___x_1700_, v___x_1701_);
if (v___x_1702_ == 0)
{
lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; 
v___x_1703_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1704_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1702_);
v___x_1705_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1706_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1704_, 3);
v___x_1707_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1704_);
lean_ctor_set(v___x_1707_, 1, v___x_1706_);
v___x_1708_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1709_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1709_, 0, v___x_1704_);
lean_ctor_set(v___x_1709_, 1, v___x_1708_);
v___x_1710_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1711_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1711_, 0, v___x_1704_);
lean_ctor_set(v___x_1711_, 1, v___x_1710_);
v___x_1712_ = l_Lean_Syntax_node5(v___x_1704_, v___x_1705_, v___x_1707_, v___x_1700_, v___x_1709_, v___x_1703_, v___x_1711_);
v___x_1713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1713_, 0, v___x_1712_);
lean_ctor_set(v___x_1713_, 1, v_a_1688_);
return v___x_1713_;
}
else
{
lean_object* v___x_1714_; uint8_t v___x_1715_; 
v___x_1714_ = l_Lean_Syntax_getArg(v___x_1700_, v___x_1693_);
v___x_1715_ = l_Lean_Syntax_matchesNull(v___x_1714_, v___x_1699_);
if (v___x_1715_ == 0)
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; 
v___x_1716_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1717_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1715_);
v___x_1718_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1719_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1717_, 3);
v___x_1720_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1720_, 0, v___x_1717_);
lean_ctor_set(v___x_1720_, 1, v___x_1719_);
v___x_1721_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1722_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1722_, 0, v___x_1717_);
lean_ctor_set(v___x_1722_, 1, v___x_1721_);
v___x_1723_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1724_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1724_, 0, v___x_1717_);
lean_ctor_set(v___x_1724_, 1, v___x_1723_);
v___x_1725_ = l_Lean_Syntax_node5(v___x_1717_, v___x_1718_, v___x_1720_, v___x_1700_, v___x_1722_, v___x_1716_, v___x_1724_);
v___x_1726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1726_, 0, v___x_1725_);
lean_ctor_set(v___x_1726_, 1, v_a_1688_);
return v___x_1726_;
}
else
{
lean_object* v___x_1727_; lean_object* v___x_1728_; uint8_t v___x_1729_; 
v___x_1727_ = l_Lean_Syntax_getArg(v___x_1700_, v___x_1695_);
v___x_1728_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__4));
lean_inc(v___x_1727_);
v___x_1729_ = l_Lean_Syntax_isOfKind(v___x_1727_, v___x_1728_);
if (v___x_1729_ == 0)
{
lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; 
lean_dec(v___x_1727_);
v___x_1730_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1731_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1729_);
v___x_1732_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1733_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1731_, 3);
v___x_1734_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1734_, 0, v___x_1731_);
lean_ctor_set(v___x_1734_, 1, v___x_1733_);
v___x_1735_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1736_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1736_, 0, v___x_1731_);
lean_ctor_set(v___x_1736_, 1, v___x_1735_);
v___x_1737_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1738_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1738_, 0, v___x_1731_);
lean_ctor_set(v___x_1738_, 1, v___x_1737_);
v___x_1739_ = l_Lean_Syntax_node5(v___x_1731_, v___x_1732_, v___x_1734_, v___x_1700_, v___x_1736_, v___x_1730_, v___x_1738_);
v___x_1740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1739_);
lean_ctor_set(v___x_1740_, 1, v_a_1688_);
return v___x_1740_;
}
else
{
lean_object* v___x_1741_; lean_object* v___x_1742_; uint8_t v___x_1743_; 
v___x_1741_ = l_Lean_Syntax_getArg(v___x_1727_, v___x_1699_);
lean_dec(v___x_1727_);
v___x_1742_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_1741_);
v___x_1743_ = l_Lean_Syntax_matchesNull(v___x_1741_, v___x_1742_);
if (v___x_1743_ == 0)
{
lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; 
lean_dec(v___x_1741_);
v___x_1744_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1745_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1743_);
v___x_1746_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1747_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1745_, 3);
v___x_1748_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1748_, 0, v___x_1745_);
lean_ctor_set(v___x_1748_, 1, v___x_1747_);
v___x_1749_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1750_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1750_, 0, v___x_1745_);
lean_ctor_set(v___x_1750_, 1, v___x_1749_);
v___x_1751_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1752_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1752_, 0, v___x_1745_);
lean_ctor_set(v___x_1752_, 1, v___x_1751_);
v___x_1753_ = l_Lean_Syntax_node5(v___x_1745_, v___x_1746_, v___x_1748_, v___x_1700_, v___x_1750_, v___x_1744_, v___x_1752_);
v___x_1754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1754_, 0, v___x_1753_);
lean_ctor_set(v___x_1754_, 1, v_a_1688_);
return v___x_1754_;
}
else
{
lean_object* v___x_1755_; lean_object* v___x_1756_; uint8_t v___x_1757_; 
v___x_1755_ = l_Lean_Syntax_getArg(v___x_1741_, v___x_1699_);
v___x_1756_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__6));
lean_inc(v___x_1755_);
v___x_1757_ = l_Lean_Syntax_isOfKind(v___x_1755_, v___x_1756_);
if (v___x_1757_ == 0)
{
lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; 
lean_dec(v___x_1755_);
lean_dec(v___x_1741_);
v___x_1758_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1759_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1757_);
v___x_1760_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1761_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1759_, 3);
v___x_1762_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1762_, 0, v___x_1759_);
lean_ctor_set(v___x_1762_, 1, v___x_1761_);
v___x_1763_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1764_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1764_, 0, v___x_1759_);
lean_ctor_set(v___x_1764_, 1, v___x_1763_);
v___x_1765_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1766_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1766_, 0, v___x_1759_);
lean_ctor_set(v___x_1766_, 1, v___x_1765_);
v___x_1767_ = l_Lean_Syntax_node5(v___x_1759_, v___x_1760_, v___x_1762_, v___x_1700_, v___x_1764_, v___x_1758_, v___x_1766_);
v___x_1768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1768_, 0, v___x_1767_);
lean_ctor_set(v___x_1768_, 1, v_a_1688_);
return v___x_1768_;
}
else
{
lean_object* v___x_1769_; lean_object* v___x_1770_; uint8_t v___x_1771_; 
v___x_1769_ = l_Lean_Syntax_getArg(v___x_1755_, v___x_1699_);
v___x_1770_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__8));
lean_inc(v___x_1769_);
v___x_1771_ = l_Lean_Syntax_isOfKind(v___x_1769_, v___x_1770_);
if (v___x_1771_ == 0)
{
lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; 
lean_dec(v___x_1769_);
lean_dec(v___x_1755_);
lean_dec(v___x_1741_);
v___x_1772_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1773_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1771_);
v___x_1774_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1775_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1773_, 3);
v___x_1776_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1776_, 0, v___x_1773_);
lean_ctor_set(v___x_1776_, 1, v___x_1775_);
v___x_1777_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1778_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1778_, 0, v___x_1773_);
lean_ctor_set(v___x_1778_, 1, v___x_1777_);
v___x_1779_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1780_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1780_, 0, v___x_1773_);
lean_ctor_set(v___x_1780_, 1, v___x_1779_);
v___x_1781_ = l_Lean_Syntax_node5(v___x_1773_, v___x_1774_, v___x_1776_, v___x_1700_, v___x_1778_, v___x_1772_, v___x_1780_);
v___x_1782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1782_, 0, v___x_1781_);
lean_ctor_set(v___x_1782_, 1, v_a_1688_);
return v___x_1782_;
}
else
{
lean_object* v___x_1783_; lean_object* v___x_1784_; uint8_t v___x_1785_; 
v___x_1783_ = l_Lean_Syntax_getArg(v___x_1769_, v___x_1699_);
v___x_1784_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__10));
v___x_1785_ = l_Lean_Syntax_matchesIdent(v___x_1783_, v___x_1784_);
lean_dec(v___x_1783_);
if (v___x_1785_ == 0)
{
lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; 
lean_dec(v___x_1769_);
lean_dec(v___x_1755_);
lean_dec(v___x_1741_);
v___x_1786_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1787_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1785_);
v___x_1788_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1789_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1787_, 3);
v___x_1790_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1790_, 0, v___x_1787_);
lean_ctor_set(v___x_1790_, 1, v___x_1789_);
v___x_1791_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1792_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1792_, 0, v___x_1787_);
lean_ctor_set(v___x_1792_, 1, v___x_1791_);
v___x_1793_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1794_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1794_, 0, v___x_1787_);
lean_ctor_set(v___x_1794_, 1, v___x_1793_);
v___x_1795_ = l_Lean_Syntax_node5(v___x_1787_, v___x_1788_, v___x_1790_, v___x_1700_, v___x_1792_, v___x_1786_, v___x_1794_);
v___x_1796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1796_, 0, v___x_1795_);
lean_ctor_set(v___x_1796_, 1, v_a_1688_);
return v___x_1796_;
}
else
{
lean_object* v___x_1797_; uint8_t v___x_1798_; 
v___x_1797_ = l_Lean_Syntax_getArg(v___x_1769_, v___x_1693_);
lean_dec(v___x_1769_);
v___x_1798_ = l_Lean_Syntax_matchesNull(v___x_1797_, v___x_1699_);
if (v___x_1798_ == 0)
{
lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; 
lean_dec(v___x_1755_);
lean_dec(v___x_1741_);
v___x_1799_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1800_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1798_);
v___x_1801_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1802_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1800_, 3);
v___x_1803_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1803_, 0, v___x_1800_);
lean_ctor_set(v___x_1803_, 1, v___x_1802_);
v___x_1804_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1805_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1805_, 0, v___x_1800_);
lean_ctor_set(v___x_1805_, 1, v___x_1804_);
v___x_1806_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1807_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1807_, 0, v___x_1800_);
lean_ctor_set(v___x_1807_, 1, v___x_1806_);
v___x_1808_ = l_Lean_Syntax_node5(v___x_1800_, v___x_1801_, v___x_1803_, v___x_1700_, v___x_1805_, v___x_1799_, v___x_1807_);
v___x_1809_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1809_, 0, v___x_1808_);
lean_ctor_set(v___x_1809_, 1, v_a_1688_);
return v___x_1809_;
}
else
{
lean_object* v___x_1810_; lean_object* v___x_1811_; uint8_t v___x_1812_; 
v___x_1810_ = l_Lean_Syntax_getArg(v___x_1755_, v___x_1693_);
lean_dec(v___x_1755_);
v___x_1811_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_1810_);
v___x_1812_ = l_Lean_Syntax_matchesNull(v___x_1810_, v___x_1811_);
if (v___x_1812_ == 0)
{
lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; 
lean_dec(v___x_1810_);
lean_dec(v___x_1741_);
v___x_1813_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1814_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1812_);
v___x_1815_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1816_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1814_, 3);
v___x_1817_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1817_, 0, v___x_1814_);
lean_ctor_set(v___x_1817_, 1, v___x_1816_);
v___x_1818_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1819_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1819_, 0, v___x_1814_);
lean_ctor_set(v___x_1819_, 1, v___x_1818_);
v___x_1820_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1821_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1821_, 0, v___x_1814_);
lean_ctor_set(v___x_1821_, 1, v___x_1820_);
v___x_1822_ = l_Lean_Syntax_node5(v___x_1814_, v___x_1815_, v___x_1817_, v___x_1700_, v___x_1819_, v___x_1813_, v___x_1821_);
v___x_1823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1823_, 0, v___x_1822_);
lean_ctor_set(v___x_1823_, 1, v_a_1688_);
return v___x_1823_;
}
else
{
lean_object* v___x_1824_; uint8_t v___x_1825_; 
v___x_1824_ = l_Lean_Syntax_getArg(v___x_1810_, v___x_1699_);
v___x_1825_ = l_Lean_Syntax_matchesNull(v___x_1824_, v___x_1699_);
if (v___x_1825_ == 0)
{
lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; 
lean_dec(v___x_1810_);
lean_dec(v___x_1741_);
v___x_1826_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1827_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1825_);
v___x_1828_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1829_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1827_, 3);
v___x_1830_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1830_, 0, v___x_1827_);
lean_ctor_set(v___x_1830_, 1, v___x_1829_);
v___x_1831_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1832_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1832_, 0, v___x_1827_);
lean_ctor_set(v___x_1832_, 1, v___x_1831_);
v___x_1833_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1834_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1834_, 0, v___x_1827_);
lean_ctor_set(v___x_1834_, 1, v___x_1833_);
v___x_1835_ = l_Lean_Syntax_node5(v___x_1827_, v___x_1828_, v___x_1830_, v___x_1700_, v___x_1832_, v___x_1826_, v___x_1834_);
v___x_1836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1836_, 0, v___x_1835_);
lean_ctor_set(v___x_1836_, 1, v_a_1688_);
return v___x_1836_;
}
else
{
lean_object* v___x_1837_; uint8_t v___x_1838_; 
v___x_1837_ = l_Lean_Syntax_getArg(v___x_1810_, v___x_1693_);
v___x_1838_ = l_Lean_Syntax_matchesNull(v___x_1837_, v___x_1699_);
if (v___x_1838_ == 0)
{
lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; 
lean_dec(v___x_1810_);
lean_dec(v___x_1741_);
v___x_1839_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1840_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1838_);
v___x_1841_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1842_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1840_, 3);
v___x_1843_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1843_, 0, v___x_1840_);
lean_ctor_set(v___x_1843_, 1, v___x_1842_);
v___x_1844_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1845_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1845_, 0, v___x_1840_);
lean_ctor_set(v___x_1845_, 1, v___x_1844_);
v___x_1846_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1847_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1840_);
lean_ctor_set(v___x_1847_, 1, v___x_1846_);
v___x_1848_ = l_Lean_Syntax_node5(v___x_1840_, v___x_1841_, v___x_1843_, v___x_1700_, v___x_1845_, v___x_1839_, v___x_1847_);
v___x_1849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1849_, 0, v___x_1848_);
lean_ctor_set(v___x_1849_, 1, v_a_1688_);
return v___x_1849_;
}
else
{
lean_object* v___x_1850_; lean_object* v___x_1851_; uint8_t v___x_1852_; 
v___x_1850_ = l_Lean_Syntax_getArg(v___x_1810_, v___x_1695_);
lean_dec(v___x_1810_);
v___x_1851_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__12));
lean_inc(v___x_1850_);
v___x_1852_ = l_Lean_Syntax_isOfKind(v___x_1850_, v___x_1851_);
if (v___x_1852_ == 0)
{
lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; 
lean_dec(v___x_1850_);
lean_dec(v___x_1741_);
v___x_1853_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1854_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1852_);
v___x_1855_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1856_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1854_, 3);
v___x_1857_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1857_, 0, v___x_1854_);
lean_ctor_set(v___x_1857_, 1, v___x_1856_);
v___x_1858_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1859_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1859_, 0, v___x_1854_);
lean_ctor_set(v___x_1859_, 1, v___x_1858_);
v___x_1860_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1861_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1861_, 0, v___x_1854_);
lean_ctor_set(v___x_1861_, 1, v___x_1860_);
v___x_1862_ = l_Lean_Syntax_node5(v___x_1854_, v___x_1855_, v___x_1857_, v___x_1700_, v___x_1859_, v___x_1853_, v___x_1861_);
v___x_1863_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1863_, 0, v___x_1862_);
lean_ctor_set(v___x_1863_, 1, v_a_1688_);
return v___x_1863_;
}
else
{
lean_object* v___x_1864_; uint8_t v___x_1865_; 
v___x_1864_ = l_Lean_Syntax_getArg(v___x_1850_, v___x_1693_);
v___x_1865_ = l_Lean_Syntax_matchesNull(v___x_1864_, v___x_1699_);
if (v___x_1865_ == 0)
{
lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
lean_dec(v___x_1850_);
lean_dec(v___x_1741_);
v___x_1866_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1867_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1865_);
v___x_1868_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1869_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1867_, 3);
v___x_1870_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1870_, 0, v___x_1867_);
lean_ctor_set(v___x_1870_, 1, v___x_1869_);
v___x_1871_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1872_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1872_, 0, v___x_1867_);
lean_ctor_set(v___x_1872_, 1, v___x_1871_);
v___x_1873_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1874_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1874_, 0, v___x_1867_);
lean_ctor_set(v___x_1874_, 1, v___x_1873_);
v___x_1875_ = l_Lean_Syntax_node5(v___x_1867_, v___x_1868_, v___x_1870_, v___x_1700_, v___x_1872_, v___x_1866_, v___x_1874_);
v___x_1876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1875_);
lean_ctor_set(v___x_1876_, 1, v_a_1688_);
return v___x_1876_;
}
else
{
lean_object* v___x_1877_; uint8_t v___x_1878_; 
v___x_1877_ = l_Lean_Syntax_getArg(v___x_1741_, v___x_1695_);
lean_inc(v___x_1877_);
v___x_1878_ = l_Lean_Syntax_isOfKind(v___x_1877_, v___x_1756_);
if (v___x_1878_ == 0)
{
lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; 
lean_dec(v___x_1877_);
lean_dec(v___x_1850_);
lean_dec(v___x_1741_);
v___x_1879_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1880_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1878_);
v___x_1881_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1882_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1880_, 3);
v___x_1883_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1883_, 0, v___x_1880_);
lean_ctor_set(v___x_1883_, 1, v___x_1882_);
v___x_1884_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1885_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1885_, 0, v___x_1880_);
lean_ctor_set(v___x_1885_, 1, v___x_1884_);
v___x_1886_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1887_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1887_, 0, v___x_1880_);
lean_ctor_set(v___x_1887_, 1, v___x_1886_);
v___x_1888_ = l_Lean_Syntax_node5(v___x_1880_, v___x_1881_, v___x_1883_, v___x_1700_, v___x_1885_, v___x_1879_, v___x_1887_);
v___x_1889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1889_, 0, v___x_1888_);
lean_ctor_set(v___x_1889_, 1, v_a_1688_);
return v___x_1889_;
}
else
{
lean_object* v___x_1890_; uint8_t v___x_1891_; 
v___x_1890_ = l_Lean_Syntax_getArg(v___x_1877_, v___x_1699_);
lean_inc(v___x_1890_);
v___x_1891_ = l_Lean_Syntax_isOfKind(v___x_1890_, v___x_1770_);
if (v___x_1891_ == 0)
{
lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; 
lean_dec(v___x_1890_);
lean_dec(v___x_1877_);
lean_dec(v___x_1850_);
lean_dec(v___x_1741_);
v___x_1892_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1893_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1891_);
v___x_1894_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1895_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1893_, 3);
v___x_1896_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1896_, 0, v___x_1893_);
lean_ctor_set(v___x_1896_, 1, v___x_1895_);
v___x_1897_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1898_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1898_, 0, v___x_1893_);
lean_ctor_set(v___x_1898_, 1, v___x_1897_);
v___x_1899_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1900_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1893_);
lean_ctor_set(v___x_1900_, 1, v___x_1899_);
v___x_1901_ = l_Lean_Syntax_node5(v___x_1893_, v___x_1894_, v___x_1896_, v___x_1700_, v___x_1898_, v___x_1892_, v___x_1900_);
v___x_1902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1902_, 0, v___x_1901_);
lean_ctor_set(v___x_1902_, 1, v_a_1688_);
return v___x_1902_;
}
else
{
lean_object* v___x_1903_; lean_object* v___x_1904_; uint8_t v___x_1905_; 
v___x_1903_ = l_Lean_Syntax_getArg(v___x_1890_, v___x_1699_);
v___x_1904_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__14));
v___x_1905_ = l_Lean_Syntax_matchesIdent(v___x_1903_, v___x_1904_);
lean_dec(v___x_1903_);
if (v___x_1905_ == 0)
{
lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; 
lean_dec(v___x_1890_);
lean_dec(v___x_1877_);
lean_dec(v___x_1850_);
lean_dec(v___x_1741_);
v___x_1906_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1907_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1905_);
v___x_1908_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1909_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1907_, 3);
v___x_1910_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1910_, 0, v___x_1907_);
lean_ctor_set(v___x_1910_, 1, v___x_1909_);
v___x_1911_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1912_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1912_, 0, v___x_1907_);
lean_ctor_set(v___x_1912_, 1, v___x_1911_);
v___x_1913_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1914_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1914_, 0, v___x_1907_);
lean_ctor_set(v___x_1914_, 1, v___x_1913_);
v___x_1915_ = l_Lean_Syntax_node5(v___x_1907_, v___x_1908_, v___x_1910_, v___x_1700_, v___x_1912_, v___x_1906_, v___x_1914_);
v___x_1916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1916_, 0, v___x_1915_);
lean_ctor_set(v___x_1916_, 1, v_a_1688_);
return v___x_1916_;
}
else
{
lean_object* v___x_1917_; uint8_t v___x_1918_; 
v___x_1917_ = l_Lean_Syntax_getArg(v___x_1890_, v___x_1693_);
lean_dec(v___x_1890_);
v___x_1918_ = l_Lean_Syntax_matchesNull(v___x_1917_, v___x_1699_);
if (v___x_1918_ == 0)
{
lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; 
lean_dec(v___x_1877_);
lean_dec(v___x_1850_);
lean_dec(v___x_1741_);
v___x_1919_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1920_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1918_);
v___x_1921_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1922_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1920_, 3);
v___x_1923_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1923_, 0, v___x_1920_);
lean_ctor_set(v___x_1923_, 1, v___x_1922_);
v___x_1924_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1925_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1925_, 0, v___x_1920_);
lean_ctor_set(v___x_1925_, 1, v___x_1924_);
v___x_1926_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1927_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1927_, 0, v___x_1920_);
lean_ctor_set(v___x_1927_, 1, v___x_1926_);
v___x_1928_ = l_Lean_Syntax_node5(v___x_1920_, v___x_1921_, v___x_1923_, v___x_1700_, v___x_1925_, v___x_1919_, v___x_1927_);
v___x_1929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1929_, 0, v___x_1928_);
lean_ctor_set(v___x_1929_, 1, v_a_1688_);
return v___x_1929_;
}
else
{
lean_object* v___x_1930_; uint8_t v___x_1931_; 
v___x_1930_ = l_Lean_Syntax_getArg(v___x_1877_, v___x_1693_);
lean_dec(v___x_1877_);
lean_inc(v___x_1930_);
v___x_1931_ = l_Lean_Syntax_matchesNull(v___x_1930_, v___x_1811_);
if (v___x_1931_ == 0)
{
lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; 
lean_dec(v___x_1930_);
lean_dec(v___x_1850_);
lean_dec(v___x_1741_);
v___x_1932_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1933_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1931_);
v___x_1934_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1935_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1933_, 3);
v___x_1936_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1936_, 0, v___x_1933_);
lean_ctor_set(v___x_1936_, 1, v___x_1935_);
v___x_1937_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1938_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1938_, 0, v___x_1933_);
lean_ctor_set(v___x_1938_, 1, v___x_1937_);
v___x_1939_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1940_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1940_, 0, v___x_1933_);
lean_ctor_set(v___x_1940_, 1, v___x_1939_);
v___x_1941_ = l_Lean_Syntax_node5(v___x_1933_, v___x_1934_, v___x_1936_, v___x_1700_, v___x_1938_, v___x_1932_, v___x_1940_);
v___x_1942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1942_, 0, v___x_1941_);
lean_ctor_set(v___x_1942_, 1, v_a_1688_);
return v___x_1942_;
}
else
{
lean_object* v___x_1943_; uint8_t v___x_1944_; 
v___x_1943_ = l_Lean_Syntax_getArg(v___x_1930_, v___x_1699_);
v___x_1944_ = l_Lean_Syntax_matchesNull(v___x_1943_, v___x_1699_);
if (v___x_1944_ == 0)
{
lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; 
lean_dec(v___x_1930_);
lean_dec(v___x_1850_);
lean_dec(v___x_1741_);
v___x_1945_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1946_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1944_);
v___x_1947_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1948_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1946_, 3);
v___x_1949_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1949_, 0, v___x_1946_);
lean_ctor_set(v___x_1949_, 1, v___x_1948_);
v___x_1950_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1951_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1951_, 0, v___x_1946_);
lean_ctor_set(v___x_1951_, 1, v___x_1950_);
v___x_1952_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1953_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1953_, 0, v___x_1946_);
lean_ctor_set(v___x_1953_, 1, v___x_1952_);
v___x_1954_ = l_Lean_Syntax_node5(v___x_1946_, v___x_1947_, v___x_1949_, v___x_1700_, v___x_1951_, v___x_1945_, v___x_1953_);
v___x_1955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1955_, 0, v___x_1954_);
lean_ctor_set(v___x_1955_, 1, v_a_1688_);
return v___x_1955_;
}
else
{
lean_object* v___x_1956_; uint8_t v___x_1957_; 
v___x_1956_ = l_Lean_Syntax_getArg(v___x_1930_, v___x_1693_);
v___x_1957_ = l_Lean_Syntax_matchesNull(v___x_1956_, v___x_1699_);
if (v___x_1957_ == 0)
{
lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; 
lean_dec(v___x_1930_);
lean_dec(v___x_1850_);
lean_dec(v___x_1741_);
v___x_1958_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1959_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1957_);
v___x_1960_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1961_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1959_, 3);
v___x_1962_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1962_, 0, v___x_1959_);
lean_ctor_set(v___x_1962_, 1, v___x_1961_);
v___x_1963_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1964_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1964_, 0, v___x_1959_);
lean_ctor_set(v___x_1964_, 1, v___x_1963_);
v___x_1965_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1966_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1959_);
lean_ctor_set(v___x_1966_, 1, v___x_1965_);
v___x_1967_ = l_Lean_Syntax_node5(v___x_1959_, v___x_1960_, v___x_1962_, v___x_1700_, v___x_1964_, v___x_1958_, v___x_1966_);
v___x_1968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1968_, 0, v___x_1967_);
lean_ctor_set(v___x_1968_, 1, v_a_1688_);
return v___x_1968_;
}
else
{
lean_object* v___x_1969_; uint8_t v___x_1970_; 
v___x_1969_ = l_Lean_Syntax_getArg(v___x_1930_, v___x_1695_);
lean_dec(v___x_1930_);
lean_inc(v___x_1969_);
v___x_1970_ = l_Lean_Syntax_isOfKind(v___x_1969_, v___x_1851_);
if (v___x_1970_ == 0)
{
lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; 
lean_dec(v___x_1969_);
lean_dec(v___x_1850_);
lean_dec(v___x_1741_);
v___x_1971_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1972_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1970_);
v___x_1973_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1974_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1972_, 3);
v___x_1975_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1975_, 0, v___x_1972_);
lean_ctor_set(v___x_1975_, 1, v___x_1974_);
v___x_1976_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1977_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1977_, 0, v___x_1972_);
lean_ctor_set(v___x_1977_, 1, v___x_1976_);
v___x_1978_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1979_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1979_, 0, v___x_1972_);
lean_ctor_set(v___x_1979_, 1, v___x_1978_);
v___x_1980_ = l_Lean_Syntax_node5(v___x_1972_, v___x_1973_, v___x_1975_, v___x_1700_, v___x_1977_, v___x_1971_, v___x_1979_);
v___x_1981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1981_, 0, v___x_1980_);
lean_ctor_set(v___x_1981_, 1, v_a_1688_);
return v___x_1981_;
}
else
{
lean_object* v___x_1982_; uint8_t v___x_1983_; 
v___x_1982_ = l_Lean_Syntax_getArg(v___x_1969_, v___x_1693_);
v___x_1983_ = l_Lean_Syntax_matchesNull(v___x_1982_, v___x_1699_);
if (v___x_1983_ == 0)
{
lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; 
lean_dec(v___x_1969_);
lean_dec(v___x_1850_);
lean_dec(v___x_1741_);
v___x_1984_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1985_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1983_);
v___x_1986_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1987_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1985_, 3);
v___x_1988_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1988_, 0, v___x_1985_);
lean_ctor_set(v___x_1988_, 1, v___x_1987_);
v___x_1989_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1990_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1990_, 0, v___x_1985_);
lean_ctor_set(v___x_1990_, 1, v___x_1989_);
v___x_1991_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1992_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1992_, 0, v___x_1985_);
lean_ctor_set(v___x_1992_, 1, v___x_1991_);
v___x_1993_ = l_Lean_Syntax_node5(v___x_1985_, v___x_1986_, v___x_1988_, v___x_1700_, v___x_1990_, v___x_1984_, v___x_1992_);
v___x_1994_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1994_, 0, v___x_1993_);
lean_ctor_set(v___x_1994_, 1, v_a_1688_);
return v___x_1994_;
}
else
{
lean_object* v___x_1995_; lean_object* v___x_1996_; uint8_t v___x_1997_; 
v___x_1995_ = lean_unsigned_to_nat(4u);
v___x_1996_ = l_Lean_Syntax_getArg(v___x_1741_, v___x_1995_);
lean_dec(v___x_1741_);
lean_inc(v___x_1996_);
v___x_1997_ = l_Lean_Syntax_isOfKind(v___x_1996_, v___x_1756_);
if (v___x_1997_ == 0)
{
lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; 
lean_dec(v___x_1996_);
lean_dec(v___x_1969_);
lean_dec(v___x_1850_);
v___x_1998_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_1999_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_1997_);
v___x_2000_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2001_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1999_, 3);
v___x_2002_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2002_, 0, v___x_1999_);
lean_ctor_set(v___x_2002_, 1, v___x_2001_);
v___x_2003_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2004_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2004_, 0, v___x_1999_);
lean_ctor_set(v___x_2004_, 1, v___x_2003_);
v___x_2005_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2006_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2006_, 0, v___x_1999_);
lean_ctor_set(v___x_2006_, 1, v___x_2005_);
v___x_2007_ = l_Lean_Syntax_node5(v___x_1999_, v___x_2000_, v___x_2002_, v___x_1700_, v___x_2004_, v___x_1998_, v___x_2006_);
v___x_2008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2008_, 0, v___x_2007_);
lean_ctor_set(v___x_2008_, 1, v_a_1688_);
return v___x_2008_;
}
else
{
lean_object* v___x_2009_; uint8_t v___x_2010_; 
v___x_2009_ = l_Lean_Syntax_getArg(v___x_1996_, v___x_1699_);
lean_inc(v___x_2009_);
v___x_2010_ = l_Lean_Syntax_isOfKind(v___x_2009_, v___x_1770_);
if (v___x_2010_ == 0)
{
lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; 
lean_dec(v___x_2009_);
lean_dec(v___x_1996_);
lean_dec(v___x_1969_);
lean_dec(v___x_1850_);
v___x_2011_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_2012_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_2010_);
v___x_2013_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2014_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2012_, 3);
v___x_2015_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2015_, 0, v___x_2012_);
lean_ctor_set(v___x_2015_, 1, v___x_2014_);
v___x_2016_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2017_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2017_, 0, v___x_2012_);
lean_ctor_set(v___x_2017_, 1, v___x_2016_);
v___x_2018_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2019_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2019_, 0, v___x_2012_);
lean_ctor_set(v___x_2019_, 1, v___x_2018_);
v___x_2020_ = l_Lean_Syntax_node5(v___x_2012_, v___x_2013_, v___x_2015_, v___x_1700_, v___x_2017_, v___x_2011_, v___x_2019_);
v___x_2021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2021_, 0, v___x_2020_);
lean_ctor_set(v___x_2021_, 1, v_a_1688_);
return v___x_2021_;
}
else
{
lean_object* v___x_2022_; lean_object* v___x_2023_; uint8_t v___x_2024_; 
v___x_2022_ = l_Lean_Syntax_getArg(v___x_2009_, v___x_1699_);
v___x_2023_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__16));
v___x_2024_ = l_Lean_Syntax_matchesIdent(v___x_2022_, v___x_2023_);
lean_dec(v___x_2022_);
if (v___x_2024_ == 0)
{
lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; 
lean_dec(v___x_2009_);
lean_dec(v___x_1996_);
lean_dec(v___x_1969_);
lean_dec(v___x_1850_);
v___x_2025_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_2026_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_2024_);
v___x_2027_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2028_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2026_, 3);
v___x_2029_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2029_, 0, v___x_2026_);
lean_ctor_set(v___x_2029_, 1, v___x_2028_);
v___x_2030_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2031_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2031_, 0, v___x_2026_);
lean_ctor_set(v___x_2031_, 1, v___x_2030_);
v___x_2032_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2033_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2033_, 0, v___x_2026_);
lean_ctor_set(v___x_2033_, 1, v___x_2032_);
v___x_2034_ = l_Lean_Syntax_node5(v___x_2026_, v___x_2027_, v___x_2029_, v___x_1700_, v___x_2031_, v___x_2025_, v___x_2033_);
v___x_2035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2035_, 0, v___x_2034_);
lean_ctor_set(v___x_2035_, 1, v_a_1688_);
return v___x_2035_;
}
else
{
lean_object* v___x_2036_; uint8_t v___x_2037_; 
v___x_2036_ = l_Lean_Syntax_getArg(v___x_2009_, v___x_1693_);
lean_dec(v___x_2009_);
v___x_2037_ = l_Lean_Syntax_matchesNull(v___x_2036_, v___x_1699_);
if (v___x_2037_ == 0)
{
lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; 
lean_dec(v___x_1996_);
lean_dec(v___x_1969_);
lean_dec(v___x_1850_);
v___x_2038_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_2039_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_2037_);
v___x_2040_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2041_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2039_, 3);
v___x_2042_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2042_, 0, v___x_2039_);
lean_ctor_set(v___x_2042_, 1, v___x_2041_);
v___x_2043_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2044_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2044_, 0, v___x_2039_);
lean_ctor_set(v___x_2044_, 1, v___x_2043_);
v___x_2045_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2046_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2046_, 0, v___x_2039_);
lean_ctor_set(v___x_2046_, 1, v___x_2045_);
v___x_2047_ = l_Lean_Syntax_node5(v___x_2039_, v___x_2040_, v___x_2042_, v___x_1700_, v___x_2044_, v___x_2038_, v___x_2046_);
v___x_2048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2048_, 0, v___x_2047_);
lean_ctor_set(v___x_2048_, 1, v_a_1688_);
return v___x_2048_;
}
else
{
lean_object* v___x_2049_; uint8_t v___x_2050_; 
v___x_2049_ = l_Lean_Syntax_getArg(v___x_1996_, v___x_1693_);
lean_dec(v___x_1996_);
lean_inc(v___x_2049_);
v___x_2050_ = l_Lean_Syntax_matchesNull(v___x_2049_, v___x_1811_);
if (v___x_2050_ == 0)
{
lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; 
lean_dec(v___x_2049_);
lean_dec(v___x_1969_);
lean_dec(v___x_1850_);
v___x_2051_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_2052_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_2050_);
v___x_2053_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2054_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2052_, 3);
v___x_2055_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2055_, 0, v___x_2052_);
lean_ctor_set(v___x_2055_, 1, v___x_2054_);
v___x_2056_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2057_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2057_, 0, v___x_2052_);
lean_ctor_set(v___x_2057_, 1, v___x_2056_);
v___x_2058_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2059_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2059_, 0, v___x_2052_);
lean_ctor_set(v___x_2059_, 1, v___x_2058_);
v___x_2060_ = l_Lean_Syntax_node5(v___x_2052_, v___x_2053_, v___x_2055_, v___x_1700_, v___x_2057_, v___x_2051_, v___x_2059_);
v___x_2061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2061_, 0, v___x_2060_);
lean_ctor_set(v___x_2061_, 1, v_a_1688_);
return v___x_2061_;
}
else
{
lean_object* v___x_2062_; uint8_t v___x_2063_; 
v___x_2062_ = l_Lean_Syntax_getArg(v___x_2049_, v___x_1699_);
v___x_2063_ = l_Lean_Syntax_matchesNull(v___x_2062_, v___x_1699_);
if (v___x_2063_ == 0)
{
lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; 
lean_dec(v___x_2049_);
lean_dec(v___x_1969_);
lean_dec(v___x_1850_);
v___x_2064_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_2065_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_2063_);
v___x_2066_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2067_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2065_, 3);
v___x_2068_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2068_, 0, v___x_2065_);
lean_ctor_set(v___x_2068_, 1, v___x_2067_);
v___x_2069_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2070_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2070_, 0, v___x_2065_);
lean_ctor_set(v___x_2070_, 1, v___x_2069_);
v___x_2071_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2072_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2072_, 0, v___x_2065_);
lean_ctor_set(v___x_2072_, 1, v___x_2071_);
v___x_2073_ = l_Lean_Syntax_node5(v___x_2065_, v___x_2066_, v___x_2068_, v___x_1700_, v___x_2070_, v___x_2064_, v___x_2072_);
v___x_2074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2074_, 0, v___x_2073_);
lean_ctor_set(v___x_2074_, 1, v_a_1688_);
return v___x_2074_;
}
else
{
lean_object* v___x_2075_; uint8_t v___x_2076_; 
v___x_2075_ = l_Lean_Syntax_getArg(v___x_2049_, v___x_1693_);
v___x_2076_ = l_Lean_Syntax_matchesNull(v___x_2075_, v___x_1699_);
if (v___x_2076_ == 0)
{
lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; 
lean_dec(v___x_2049_);
lean_dec(v___x_1969_);
lean_dec(v___x_1850_);
v___x_2077_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_2078_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_2076_);
v___x_2079_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2080_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2078_, 3);
v___x_2081_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2081_, 0, v___x_2078_);
lean_ctor_set(v___x_2081_, 1, v___x_2080_);
v___x_2082_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2083_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2083_, 0, v___x_2078_);
lean_ctor_set(v___x_2083_, 1, v___x_2082_);
v___x_2084_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2085_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2085_, 0, v___x_2078_);
lean_ctor_set(v___x_2085_, 1, v___x_2084_);
v___x_2086_ = l_Lean_Syntax_node5(v___x_2078_, v___x_2079_, v___x_2081_, v___x_1700_, v___x_2083_, v___x_2077_, v___x_2085_);
v___x_2087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2087_, 0, v___x_2086_);
lean_ctor_set(v___x_2087_, 1, v_a_1688_);
return v___x_2087_;
}
else
{
lean_object* v___x_2088_; uint8_t v___x_2089_; 
v___x_2088_ = l_Lean_Syntax_getArg(v___x_2049_, v___x_1695_);
lean_dec(v___x_2049_);
lean_inc(v___x_2088_);
v___x_2089_ = l_Lean_Syntax_isOfKind(v___x_2088_, v___x_1851_);
if (v___x_2089_ == 0)
{
lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; 
lean_dec(v___x_2088_);
lean_dec(v___x_1969_);
lean_dec(v___x_1850_);
v___x_2090_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_2091_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_2089_);
v___x_2092_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2093_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2091_, 3);
v___x_2094_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2094_, 0, v___x_2091_);
lean_ctor_set(v___x_2094_, 1, v___x_2093_);
v___x_2095_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2096_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2096_, 0, v___x_2091_);
lean_ctor_set(v___x_2096_, 1, v___x_2095_);
v___x_2097_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2098_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2098_, 0, v___x_2091_);
lean_ctor_set(v___x_2098_, 1, v___x_2097_);
v___x_2099_ = l_Lean_Syntax_node5(v___x_2091_, v___x_2092_, v___x_2094_, v___x_1700_, v___x_2096_, v___x_2090_, v___x_2098_);
v___x_2100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2100_, 0, v___x_2099_);
lean_ctor_set(v___x_2100_, 1, v_a_1688_);
return v___x_2100_;
}
else
{
lean_object* v___x_2101_; uint8_t v___x_2102_; 
v___x_2101_ = l_Lean_Syntax_getArg(v___x_2088_, v___x_1693_);
v___x_2102_ = l_Lean_Syntax_matchesNull(v___x_2101_, v___x_1699_);
if (v___x_2102_ == 0)
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2113_; 
lean_dec(v___x_2088_);
lean_dec(v___x_1969_);
lean_dec(v___x_1850_);
v___x_2103_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_2104_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_2102_);
v___x_2105_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2106_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2104_, 3);
v___x_2107_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2107_, 0, v___x_2104_);
lean_ctor_set(v___x_2107_, 1, v___x_2106_);
v___x_2108_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2109_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2109_, 0, v___x_2104_);
lean_ctor_set(v___x_2109_, 1, v___x_2108_);
v___x_2110_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2111_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2111_, 0, v___x_2104_);
lean_ctor_set(v___x_2111_, 1, v___x_2110_);
v___x_2112_ = l_Lean_Syntax_node5(v___x_2104_, v___x_2105_, v___x_2107_, v___x_1700_, v___x_2109_, v___x_2103_, v___x_2111_);
v___x_2113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2113_, 0, v___x_2112_);
lean_ctor_set(v___x_2113_, 1, v_a_1688_);
return v___x_2113_;
}
else
{
lean_object* v___x_2114_; lean_object* v___x_2115_; uint8_t v___x_2116_; 
v___x_2114_ = l_Lean_Syntax_getArg(v___x_1700_, v___x_1811_);
v___x_2115_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__18));
lean_inc(v___x_2114_);
v___x_2116_ = l_Lean_Syntax_isOfKind(v___x_2114_, v___x_2115_);
if (v___x_2116_ == 0)
{
lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; lean_object* v___x_2127_; 
lean_dec(v___x_2114_);
lean_dec(v___x_2088_);
lean_dec(v___x_1969_);
lean_dec(v___x_1850_);
v___x_2117_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_2118_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_2116_);
v___x_2119_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2120_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2118_, 3);
v___x_2121_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2121_, 0, v___x_2118_);
lean_ctor_set(v___x_2121_, 1, v___x_2120_);
v___x_2122_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2123_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2123_, 0, v___x_2118_);
lean_ctor_set(v___x_2123_, 1, v___x_2122_);
v___x_2124_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2125_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2125_, 0, v___x_2118_);
lean_ctor_set(v___x_2125_, 1, v___x_2124_);
v___x_2126_ = l_Lean_Syntax_node5(v___x_2118_, v___x_2119_, v___x_2121_, v___x_1700_, v___x_2123_, v___x_2117_, v___x_2125_);
v___x_2127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2127_, 0, v___x_2126_);
lean_ctor_set(v___x_2127_, 1, v_a_1688_);
return v___x_2127_;
}
else
{
lean_object* v___x_2128_; uint8_t v___x_2129_; 
v___x_2128_ = l_Lean_Syntax_getArg(v___x_2114_, v___x_1699_);
lean_dec(v___x_2114_);
v___x_2129_ = l_Lean_Syntax_matchesNull(v___x_2128_, v___x_1699_);
if (v___x_2129_ == 0)
{
lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; 
lean_dec(v___x_2088_);
lean_dec(v___x_1969_);
lean_dec(v___x_1850_);
v___x_2130_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_2131_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_2129_);
v___x_2132_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2133_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2131_, 3);
v___x_2134_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2134_, 0, v___x_2131_);
lean_ctor_set(v___x_2134_, 1, v___x_2133_);
v___x_2135_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2136_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2136_, 0, v___x_2131_);
lean_ctor_set(v___x_2136_, 1, v___x_2135_);
v___x_2137_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2138_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2138_, 0, v___x_2131_);
lean_ctor_set(v___x_2138_, 1, v___x_2137_);
v___x_2139_ = l_Lean_Syntax_node5(v___x_2131_, v___x_2132_, v___x_2134_, v___x_1700_, v___x_2136_, v___x_2130_, v___x_2138_);
v___x_2140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2140_, 0, v___x_2139_);
lean_ctor_set(v___x_2140_, 1, v_a_1688_);
return v___x_2140_;
}
else
{
lean_object* v___x_2141_; uint8_t v___x_2142_; 
v___x_2141_ = l_Lean_Syntax_getArg(v___x_1700_, v___x_1995_);
v___x_2142_ = l_Lean_Syntax_matchesNull(v___x_2141_, v___x_1699_);
if (v___x_2142_ == 0)
{
lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2146_; lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; 
lean_dec(v___x_2088_);
lean_dec(v___x_1969_);
lean_dec(v___x_1850_);
v___x_2143_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_2144_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_2142_);
v___x_2145_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2146_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2144_, 3);
v___x_2147_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2147_, 0, v___x_2144_);
lean_ctor_set(v___x_2147_, 1, v___x_2146_);
v___x_2148_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2149_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2149_, 0, v___x_2144_);
lean_ctor_set(v___x_2149_, 1, v___x_2148_);
v___x_2150_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2151_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2151_, 0, v___x_2144_);
lean_ctor_set(v___x_2151_, 1, v___x_2150_);
v___x_2152_ = l_Lean_Syntax_node5(v___x_2144_, v___x_2145_, v___x_2147_, v___x_1700_, v___x_2149_, v___x_2143_, v___x_2151_);
v___x_2153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2153_, 0, v___x_2152_);
lean_ctor_set(v___x_2153_, 1, v_a_1688_);
return v___x_2153_;
}
else
{
lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; uint8_t v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; 
lean_dec(v___x_1700_);
v___x_2154_ = l_Lean_Syntax_getArg(v___x_1850_, v___x_1695_);
lean_dec(v___x_1850_);
v___x_2155_ = l_Lean_Syntax_getArg(v___x_1969_, v___x_1695_);
lean_dec(v___x_1969_);
v___x_2156_ = l_Lean_Syntax_getArg(v___x_2088_, v___x_1695_);
lean_dec(v___x_2088_);
v___x_2157_ = l_Lean_Syntax_getArg(v___x_1694_, v___x_1693_);
lean_dec(v___x_1694_);
v___x_2158_ = 0;
v___x_2159_ = l_Lean_SourceInfo_fromRef(v_a_1687_, v___x_2158_);
v___x_2160_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1));
v___x_2161_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2159_, 7);
v___x_2162_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2162_, 0, v___x_2159_);
lean_ctor_set(v___x_2162_, 1, v___x_2161_);
v___x_2163_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2164_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2164_, 0, v___x_2159_);
lean_ctor_set(v___x_2164_, 1, v___x_2163_);
v___x_2165_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__20));
v___x_2166_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__21));
v___x_2167_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2167_, 0, v___x_2159_);
lean_ctor_set(v___x_2167_, 1, v___x_2166_);
v___x_2168_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__9));
lean_inc_ref_n(v___x_2164_, 2);
v___x_2169_ = l_Lean_Syntax_node3(v___x_2159_, v___x_2168_, v___x_2155_, v___x_2164_, v___x_2156_);
v___x_2170_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__22));
v___x_2171_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2171_, 0, v___x_2159_);
lean_ctor_set(v___x_2171_, 1, v___x_2170_);
v___x_2172_ = l_Lean_Syntax_node3(v___x_2159_, v___x_2165_, v___x_2167_, v___x_2169_, v___x_2171_);
v___x_2173_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2174_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2174_, 0, v___x_2159_);
lean_ctor_set(v___x_2174_, 1, v___x_2173_);
v___x_2175_ = l_Lean_Syntax_node7(v___x_2159_, v___x_2160_, v___x_2162_, v___x_2154_, v___x_2164_, v___x_2172_, v___x_2164_, v___x_2157_, v___x_2174_);
v___x_2176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2176_, 0, v___x_2175_);
lean_ctor_set(v___x_2176_, 1, v_a_1688_);
return v___x_2176_;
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
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___boxed(lean_object* v_x_2177_, lean_object* v_a_2178_, lean_object* v_a_2179_){
_start:
{
lean_object* v_res_2180_; 
v_res_2180_ = l_Std_Internal_Sat_AIG_unexpandDenote(v_x_2177_, v_a_2178_, v_a_2179_);
lean_dec(v_a_2178_);
return v_res_2180_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_isConstant___redArg(lean_object* v_aig_2181_, lean_object* v_ref_2182_, uint8_t v_b_2183_){
_start:
{
lean_object* v_gate_2184_; uint8_t v_invert_2185_; lean_object* v_decls_2186_; lean_object* v_decl_2187_; 
v_gate_2184_ = lean_ctor_get(v_ref_2182_, 0);
v_invert_2185_ = lean_ctor_get_uint8(v_ref_2182_, sizeof(void*)*1);
v_decls_2186_ = lean_ctor_get(v_aig_2181_, 0);
v_decl_2187_ = lean_array_fget_borrowed(v_decls_2186_, v_gate_2184_);
if (lean_obj_tag(v_decl_2187_) == 0)
{
if (v_b_2183_ == 0)
{
if (v_invert_2185_ == 0)
{
uint8_t v___x_2188_; 
v___x_2188_ = 1;
return v___x_2188_;
}
else
{
return v_b_2183_;
}
}
else
{
return v_invert_2185_;
}
}
else
{
uint8_t v___x_2189_; 
v___x_2189_ = 0;
return v___x_2189_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_isConstant___redArg___boxed(lean_object* v_aig_2190_, lean_object* v_ref_2191_, lean_object* v_b_2192_){
_start:
{
uint8_t v_b_boxed_2193_; uint8_t v_res_2194_; lean_object* v_r_2195_; 
v_b_boxed_2193_ = lean_unbox(v_b_2192_);
v_res_2194_ = l_Std_Internal_Sat_AIG_isConstant___redArg(v_aig_2190_, v_ref_2191_, v_b_boxed_2193_);
lean_dec_ref(v_ref_2191_);
lean_dec_ref(v_aig_2190_);
v_r_2195_ = lean_box(v_res_2194_);
return v_r_2195_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_isConstant(lean_object* v_00_u03b1_2196_, lean_object* v_inst_2197_, lean_object* v_inst_2198_, lean_object* v_aig_2199_, lean_object* v_ref_2200_, uint8_t v_b_2201_){
_start:
{
uint8_t v___x_2202_; 
v___x_2202_ = l_Std_Internal_Sat_AIG_isConstant___redArg(v_aig_2199_, v_ref_2200_, v_b_2201_);
return v___x_2202_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_isConstant___boxed(lean_object* v_00_u03b1_2203_, lean_object* v_inst_2204_, lean_object* v_inst_2205_, lean_object* v_aig_2206_, lean_object* v_ref_2207_, lean_object* v_b_2208_){
_start:
{
uint8_t v_b_boxed_2209_; uint8_t v_res_2210_; lean_object* v_r_2211_; 
v_b_boxed_2209_ = lean_unbox(v_b_2208_);
v_res_2210_ = l_Std_Internal_Sat_AIG_isConstant(v_00_u03b1_2203_, v_inst_2204_, v_inst_2205_, v_aig_2206_, v_ref_2207_, v_b_boxed_2209_);
lean_dec_ref(v_ref_2207_);
lean_dec_ref(v_aig_2206_);
lean_dec_ref(v_inst_2205_);
lean_dec_ref(v_inst_2204_);
v_r_2211_ = lean_box(v_res_2210_);
return v_r_2211_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant___redArg(lean_object* v_aig_2212_, lean_object* v_ref_2213_){
_start:
{
lean_object* v_gate_2214_; uint8_t v_invert_2215_; lean_object* v_decls_2216_; lean_object* v_decl_2217_; 
v_gate_2214_ = lean_ctor_get(v_ref_2213_, 0);
v_invert_2215_ = lean_ctor_get_uint8(v_ref_2213_, sizeof(void*)*1);
v_decls_2216_ = lean_ctor_get(v_aig_2212_, 0);
v_decl_2217_ = lean_array_fget_borrowed(v_decls_2216_, v_gate_2214_);
if (lean_obj_tag(v_decl_2217_) == 0)
{
lean_object* v___x_2218_; lean_object* v___x_2219_; 
v___x_2218_ = lean_box(v_invert_2215_);
v___x_2219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2218_);
return v___x_2219_;
}
else
{
lean_object* v___x_2220_; 
v___x_2220_ = lean_box(0);
return v___x_2220_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant___redArg___boxed(lean_object* v_aig_2221_, lean_object* v_ref_2222_){
_start:
{
lean_object* v_res_2223_; 
v_res_2223_ = l_Std_Internal_Sat_AIG_getConstant___redArg(v_aig_2221_, v_ref_2222_);
lean_dec_ref(v_ref_2222_);
lean_dec_ref(v_aig_2221_);
return v_res_2223_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant(lean_object* v_00_u03b1_2224_, lean_object* v_inst_2225_, lean_object* v_inst_2226_, lean_object* v_aig_2227_, lean_object* v_ref_2228_){
_start:
{
lean_object* v___x_2229_; 
v___x_2229_ = l_Std_Internal_Sat_AIG_getConstant___redArg(v_aig_2227_, v_ref_2228_);
return v___x_2229_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant___boxed(lean_object* v_00_u03b1_2230_, lean_object* v_inst_2231_, lean_object* v_inst_2232_, lean_object* v_aig_2233_, lean_object* v_ref_2234_){
_start:
{
lean_object* v_res_2235_; 
v_res_2235_ = l_Std_Internal_Sat_AIG_getConstant(v_00_u03b1_2230_, v_inst_2231_, v_inst_2232_, v_aig_2233_, v_ref_2234_);
lean_dec_ref(v_ref_2234_);
lean_dec_ref(v_aig_2233_);
lean_dec_ref(v_inst_2232_);
lean_dec_ref(v_inst_2231_);
return v_res_2235_;
}
}
lean_object* runtime_initialize_Std_Data_HashSet(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Vector_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Internal_Sat_AIG_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Data_HashSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Internal_Sat_AIG_instInhabitedFanin_default = _init_l_Std_Internal_Sat_AIG_instInhabitedFanin_default();
lean_mark_persistent(l_Std_Internal_Sat_AIG_instInhabitedFanin_default);
l_Std_Internal_Sat_AIG_instInhabitedFanin = _init_l_Std_Internal_Sat_AIG_instInhabitedFanin();
lean_mark_persistent(l_Std_Internal_Sat_AIG_instInhabitedFanin);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Internal_Sat_AIG_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Std_Internal_Sat_AIG_Cache_empty___auto__1 = _init_l_Std_Internal_Sat_AIG_Cache_empty___auto__1();
lean_mark_persistent(l_Std_Internal_Sat_AIG_Cache_empty___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data_HashSet(uint8_t builtin);
lean_object* initialize_Init_Data_Vector_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Hashable(uint8_t builtin);
lean_object* initialize_Init_Data_String_Defs(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Internal_Sat_AIG_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data_HashSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Hashable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Sat_AIG_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Internal_Sat_AIG_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Internal_Sat_AIG_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
