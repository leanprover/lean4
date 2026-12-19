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
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_Basic_0__Std_Internal_Sat_AIG_Cache_get_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_Basic_0__Std_Internal_Sat_AIG_Cache_get_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_Basic_0__Std_Internal_Sat_AIG_Cache_get_x3f_match__1_splitter___redArg(lean_object* v_x_561_, lean_object* v_h__1_562_, lean_object* v_h__2_563_){
_start:
{
if (lean_obj_tag(v_x_561_) == 0)
{
lean_object* v___x_564_; 
lean_dec(v_h__1_562_);
v___x_564_ = lean_apply_1(v_h__2_563_, lean_box(0));
return v___x_564_;
}
else
{
lean_object* v_val_565_; lean_object* v___x_566_; 
lean_dec(v_h__2_563_);
v_val_565_ = lean_ctor_get(v_x_561_, 0);
lean_inc(v_val_565_);
lean_dec_ref_known(v_x_561_, 1);
v___x_566_ = lean_apply_2(v_h__1_562_, v_val_565_, lean_box(0));
return v___x_566_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_Basic_0__Std_Internal_Sat_AIG_Cache_get_x3f_match__1_splitter(lean_object* v_motive_567_, lean_object* v_x_568_, lean_object* v_h__1_569_, lean_object* v_h__2_570_){
_start:
{
if (lean_obj_tag(v_x_568_) == 0)
{
lean_object* v___x_571_; 
lean_dec(v_h__1_569_);
v___x_571_ = lean_apply_1(v_h__2_570_, lean_box(0));
return v___x_571_;
}
else
{
lean_object* v_val_572_; lean_object* v___x_573_; 
lean_dec(v_h__2_570_);
v_val_572_ = lean_ctor_get(v_x_568_, 0);
lean_inc(v_val_572_);
lean_dec_ref_known(v_x_568_, 1);
v___x_573_ = lean_apply_2(v_h__1_569_, v_val_572_, lean_box(0));
return v___x_573_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___redArg(lean_object* v_inst_574_, lean_object* v_inst_575_, lean_object* v_decls_576_, lean_object* v_idx_577_, lean_object* v_map_578_){
_start:
{
lean_object* v___x_579_; uint8_t v___x_580_; 
v___x_579_ = lean_array_get_size(v_decls_576_);
v___x_580_ = lean_nat_dec_lt(v_idx_577_, v___x_579_);
if (v___x_580_ == 0)
{
lean_dec(v_idx_577_);
lean_dec_ref(v_inst_575_);
lean_dec_ref(v_inst_574_);
return v_map_578_;
}
else
{
lean_object* v___x_581_; 
v___x_581_ = lean_array_fget_borrowed(v_decls_576_, v_idx_577_);
if (lean_obj_tag(v___x_581_) == 1)
{
lean_object* v___f_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___f_586_; lean_object* v___x_587_; 
lean_inc_ref(v_inst_575_);
v___f_582_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_Cache_insert___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_582_, 0, v_inst_575_);
lean_inc_ref(v_inst_574_);
v___x_583_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_instHashableDecl_hash___boxed), 3, 2);
lean_closure_set(v___x_583_, 0, lean_box(0));
lean_closure_set(v___x_583_, 1, v_inst_574_);
v___x_584_ = lean_unsigned_to_nat(1u);
v___x_585_ = lean_nat_add(v_idx_577_, v___x_584_);
v___f_586_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_586_, 0, v___f_582_);
lean_inc_ref(v___x_581_);
v___x_587_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_586_, v___x_583_, v_map_578_, v___x_581_, v_idx_577_);
v_idx_577_ = v___x_585_;
v_map_578_ = v___x_587_;
goto _start;
}
else
{
lean_object* v___x_589_; lean_object* v___x_590_; 
v___x_589_ = lean_unsigned_to_nat(1u);
v___x_590_ = lean_nat_add(v_idx_577_, v___x_589_);
lean_dec(v_idx_577_);
v_idx_577_ = v___x_590_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___redArg___boxed(lean_object* v_inst_592_, lean_object* v_inst_593_, lean_object* v_decls_594_, lean_object* v_idx_595_, lean_object* v_map_596_){
_start:
{
lean_object* v_res_597_; 
v_res_597_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___redArg(v_inst_592_, v_inst_593_, v_decls_594_, v_idx_595_, v_map_596_);
lean_dec_ref(v_decls_594_);
return v_res_597_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go(lean_object* v_00_u03b1_598_, lean_object* v_inst_599_, lean_object* v_inst_600_, lean_object* v_decls_601_, lean_object* v_huniq_602_, lean_object* v_idx_603_, lean_object* v_map_604_, lean_object* v_hsound_605_, lean_object* v_hcomp_606_){
_start:
{
lean_object* v___x_607_; 
v___x_607_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___redArg(v_inst_599_, v_inst_600_, v_decls_601_, v_idx_603_, v_map_604_);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___boxed(lean_object* v_00_u03b1_608_, lean_object* v_inst_609_, lean_object* v_inst_610_, lean_object* v_decls_611_, lean_object* v_huniq_612_, lean_object* v_idx_613_, lean_object* v_map_614_, lean_object* v_hsound_615_, lean_object* v_hcomp_616_){
_start:
{
lean_object* v_res_617_; 
v_res_617_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms_go(v_00_u03b1_608_, v_inst_609_, v_inst_610_, v_decls_611_, v_huniq_612_, v_idx_613_, v_map_614_, v_hsound_615_, v_hcomp_616_);
lean_dec_ref(v_decls_611_);
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms___redArg(lean_object* v_inst_618_, lean_object* v_inst_619_, lean_object* v_decls_620_){
_start:
{
lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; 
v___x_621_ = lean_unsigned_to_nat(0u);
v___x_622_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1, &l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1);
v___x_623_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms_go___redArg(v_inst_618_, v_inst_619_, v_decls_620_, v___x_621_, v___x_622_);
return v___x_623_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms___redArg___boxed(lean_object* v_inst_624_, lean_object* v_inst_625_, lean_object* v_decls_626_){
_start:
{
lean_object* v_res_627_; 
v_res_627_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms___redArg(v_inst_624_, v_inst_625_, v_decls_626_);
lean_dec_ref(v_decls_626_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms(lean_object* v_00_u03b1_628_, lean_object* v_inst_629_, lean_object* v_inst_630_, lean_object* v_decls_631_, lean_object* v_huniq_632_){
_start:
{
lean_object* v___x_633_; 
v___x_633_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms___redArg(v_inst_629_, v_inst_630_, v_decls_631_);
return v___x_633_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Cache_ofAtoms___boxed(lean_object* v_00_u03b1_634_, lean_object* v_inst_635_, lean_object* v_inst_636_, lean_object* v_decls_637_, lean_object* v_huniq_638_){
_start:
{
lean_object* v_res_639_; 
v_res_639_ = l_Std_Internal_Sat_AIG_Cache_ofAtoms(v_00_u03b1_634_, v_inst_635_, v_inst_636_, v_decls_637_, v_huniq_638_);
lean_dec_ref(v_decls_637_);
return v_res_639_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___redArg___closed__1(void){
_start:
{
lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; 
v___x_644_ = lean_obj_once(&l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1, &l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1_once, _init_l_Std_Internal_Sat_AIG_Cache_empty___redArg___closed__1);
v___x_645_ = ((lean_object*)(l_Std_Internal_Sat_AIG_empty___redArg___closed__0));
v___x_646_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_646_, 0, v___x_645_);
lean_ctor_set(v___x_646_, 1, v___x_644_);
return v___x_646_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty___redArg(){
_start:
{
lean_object* v___x_648_; 
v___x_648_ = lean_obj_once(&l_Std_Internal_Sat_AIG_empty___redArg___closed__1, &l_Std_Internal_Sat_AIG_empty___redArg___closed__1_once, _init_l_Std_Internal_Sat_AIG_empty___redArg___closed__1);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty___redArg___boxed(lean_object* v___dummy_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l_Std_Internal_Sat_AIG_empty___redArg();
return v_res_650_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_empty___closed__0(void){
_start:
{
lean_object* v___x_651_; 
v___x_651_ = l_Std_Internal_Sat_AIG_empty___redArg();
return v___x_651_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty(lean_object* v_00_u03b1_652_, lean_object* v_inst_653_, lean_object* v_inst_654_){
_start:
{
lean_object* v___x_655_; 
v___x_655_ = lean_obj_once(&l_Std_Internal_Sat_AIG_empty___closed__0, &l_Std_Internal_Sat_AIG_empty___closed__0_once, _init_l_Std_Internal_Sat_AIG_empty___closed__0);
return v___x_655_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_empty___boxed(lean_object* v_00_u03b1_656_, lean_object* v_inst_657_, lean_object* v_inst_658_){
_start:
{
lean_object* v_res_659_; 
v_res_659_ = l_Std_Internal_Sat_AIG_empty(v_00_u03b1_656_, v_inst_657_, v_inst_658_);
lean_dec_ref(v_inst_658_);
lean_dec_ref(v_inst_657_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instMembership___redArg(){
_start:
{
lean_object* v___x_661_; 
v___x_661_ = lean_box(0);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instMembership___redArg___boxed(lean_object* v___dummy_662_){
_start:
{
lean_object* v_res_663_; 
v_res_663_ = l_Std_Internal_Sat_AIG_instMembership___redArg();
return v_res_663_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instMembership(lean_object* v_00_u03b1_664_, lean_object* v_inst_665_, lean_object* v_inst_666_){
_start:
{
lean_object* v___x_667_; 
v___x_667_ = lean_box(0);
return v___x_667_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_instMembership___boxed(lean_object* v_00_u03b1_668_, lean_object* v_inst_669_, lean_object* v_inst_670_){
_start:
{
lean_object* v_res_671_; 
v_res_671_ = l_Std_Internal_Sat_AIG_instMembership(v_00_u03b1_668_, v_inst_669_, v_inst_670_);
lean_dec_ref(v_inst_670_);
lean_dec_ref(v_inst_669_);
return v_res_671_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_cast___redArg(lean_object* v_ref_672_){
_start:
{
lean_object* v_gate_673_; uint8_t v_invert_674_; lean_object* v___x_676_; uint8_t v_isShared_677_; uint8_t v_isSharedCheck_681_; 
v_gate_673_ = lean_ctor_get(v_ref_672_, 0);
v_invert_674_ = lean_ctor_get_uint8(v_ref_672_, sizeof(void*)*1);
v_isSharedCheck_681_ = !lean_is_exclusive(v_ref_672_);
if (v_isSharedCheck_681_ == 0)
{
v___x_676_ = v_ref_672_;
v_isShared_677_ = v_isSharedCheck_681_;
goto v_resetjp_675_;
}
else
{
lean_inc(v_gate_673_);
lean_dec(v_ref_672_);
v___x_676_ = lean_box(0);
v_isShared_677_ = v_isSharedCheck_681_;
goto v_resetjp_675_;
}
v_resetjp_675_:
{
lean_object* v___x_679_; 
if (v_isShared_677_ == 0)
{
v___x_679_ = v___x_676_;
goto v_reusejp_678_;
}
else
{
lean_object* v_reuseFailAlloc_680_; 
v_reuseFailAlloc_680_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_680_, 0, v_gate_673_);
lean_ctor_set_uint8(v_reuseFailAlloc_680_, sizeof(void*)*1, v_invert_674_);
v___x_679_ = v_reuseFailAlloc_680_;
goto v_reusejp_678_;
}
v_reusejp_678_:
{
return v___x_679_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_cast(lean_object* v_00_u03b1_682_, lean_object* v_inst_683_, lean_object* v_inst_684_, lean_object* v_aig1_685_, lean_object* v_aig2_686_, lean_object* v_ref_687_, lean_object* v_h_688_){
_start:
{
lean_object* v_gate_689_; uint8_t v_invert_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_697_; 
v_gate_689_ = lean_ctor_get(v_ref_687_, 0);
v_invert_690_ = lean_ctor_get_uint8(v_ref_687_, sizeof(void*)*1);
v_isSharedCheck_697_ = !lean_is_exclusive(v_ref_687_);
if (v_isSharedCheck_697_ == 0)
{
v___x_692_ = v_ref_687_;
v_isShared_693_ = v_isSharedCheck_697_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_gate_689_);
lean_dec(v_ref_687_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_697_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
lean_object* v___x_695_; 
if (v_isShared_693_ == 0)
{
v___x_695_ = v___x_692_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v_gate_689_);
lean_ctor_set_uint8(v_reuseFailAlloc_696_, sizeof(void*)*1, v_invert_690_);
v___x_695_ = v_reuseFailAlloc_696_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
return v___x_695_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_cast___boxed(lean_object* v_00_u03b1_698_, lean_object* v_inst_699_, lean_object* v_inst_700_, lean_object* v_aig1_701_, lean_object* v_aig2_702_, lean_object* v_ref_703_, lean_object* v_h_704_){
_start:
{
lean_object* v_res_705_; 
v_res_705_ = l_Std_Internal_Sat_AIG_Ref_cast(v_00_u03b1_698_, v_inst_699_, v_inst_700_, v_aig1_701_, v_aig2_702_, v_ref_703_, v_h_704_);
lean_dec_ref(v_aig2_702_);
lean_dec_ref(v_aig1_701_);
lean_dec_ref(v_inst_700_);
lean_dec_ref(v_inst_699_);
return v_res_705_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_flip___redArg(lean_object* v_ref_706_, uint8_t v_inv_707_){
_start:
{
lean_object* v_gate_708_; uint8_t v_invert_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_721_; 
v_gate_708_ = lean_ctor_get(v_ref_706_, 0);
v_invert_709_ = lean_ctor_get_uint8(v_ref_706_, sizeof(void*)*1);
v_isSharedCheck_721_ = !lean_is_exclusive(v_ref_706_);
if (v_isSharedCheck_721_ == 0)
{
v___x_711_ = v_ref_706_;
v_isShared_712_ = v_isSharedCheck_721_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_gate_708_);
lean_dec(v_ref_706_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_721_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
if (v_invert_709_ == 0)
{
if (v_inv_707_ == 0)
{
lean_del_object(v___x_711_);
goto v___jp_718_;
}
else
{
goto v___jp_713_;
}
}
else
{
if (v_inv_707_ == 0)
{
goto v___jp_713_;
}
else
{
lean_del_object(v___x_711_);
goto v___jp_718_;
}
}
v___jp_713_:
{
uint8_t v___x_714_; lean_object* v___x_716_; 
v___x_714_ = 1;
if (v_isShared_712_ == 0)
{
v___x_716_ = v___x_711_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_717_; 
v_reuseFailAlloc_717_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_717_, 0, v_gate_708_);
v___x_716_ = v_reuseFailAlloc_717_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
lean_ctor_set_uint8(v___x_716_, sizeof(void*)*1, v___x_714_);
return v___x_716_;
}
}
v___jp_718_:
{
uint8_t v___x_719_; lean_object* v___x_720_; 
v___x_719_ = 0;
v___x_720_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_720_, 0, v_gate_708_);
lean_ctor_set_uint8(v___x_720_, sizeof(void*)*1, v___x_719_);
return v___x_720_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_flip___redArg___boxed(lean_object* v_ref_722_, lean_object* v_inv_723_){
_start:
{
uint8_t v_inv_boxed_724_; lean_object* v_res_725_; 
v_inv_boxed_724_ = lean_unbox(v_inv_723_);
v_res_725_ = l_Std_Internal_Sat_AIG_Ref_flip___redArg(v_ref_722_, v_inv_boxed_724_);
return v_res_725_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_flip(lean_object* v_00_u03b1_726_, lean_object* v_inst_727_, lean_object* v_inst_728_, lean_object* v_aig_729_, lean_object* v_ref_730_, uint8_t v_inv_731_){
_start:
{
lean_object* v_gate_732_; uint8_t v_invert_733_; lean_object* v___x_735_; uint8_t v_isShared_736_; uint8_t v_isSharedCheck_745_; 
v_gate_732_ = lean_ctor_get(v_ref_730_, 0);
v_invert_733_ = lean_ctor_get_uint8(v_ref_730_, sizeof(void*)*1);
v_isSharedCheck_745_ = !lean_is_exclusive(v_ref_730_);
if (v_isSharedCheck_745_ == 0)
{
v___x_735_ = v_ref_730_;
v_isShared_736_ = v_isSharedCheck_745_;
goto v_resetjp_734_;
}
else
{
lean_inc(v_gate_732_);
lean_dec(v_ref_730_);
v___x_735_ = lean_box(0);
v_isShared_736_ = v_isSharedCheck_745_;
goto v_resetjp_734_;
}
v_resetjp_734_:
{
if (v_invert_733_ == 0)
{
if (v_inv_731_ == 0)
{
lean_del_object(v___x_735_);
goto v___jp_742_;
}
else
{
goto v___jp_737_;
}
}
else
{
if (v_inv_731_ == 0)
{
goto v___jp_737_;
}
else
{
lean_del_object(v___x_735_);
goto v___jp_742_;
}
}
v___jp_737_:
{
uint8_t v___x_738_; lean_object* v___x_740_; 
v___x_738_ = 1;
if (v_isShared_736_ == 0)
{
v___x_740_ = v___x_735_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v_gate_732_);
v___x_740_ = v_reuseFailAlloc_741_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
lean_ctor_set_uint8(v___x_740_, sizeof(void*)*1, v___x_738_);
return v___x_740_;
}
}
v___jp_742_:
{
uint8_t v___x_743_; lean_object* v___x_744_; 
v___x_743_ = 0;
v___x_744_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_744_, 0, v_gate_732_);
lean_ctor_set_uint8(v___x_744_, sizeof(void*)*1, v___x_743_);
return v___x_744_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_flip___boxed(lean_object* v_00_u03b1_746_, lean_object* v_inst_747_, lean_object* v_inst_748_, lean_object* v_aig_749_, lean_object* v_ref_750_, lean_object* v_inv_751_){
_start:
{
uint8_t v_inv_boxed_752_; lean_object* v_res_753_; 
v_inv_boxed_752_ = lean_unbox(v_inv_751_);
v_res_753_ = l_Std_Internal_Sat_AIG_Ref_flip(v_00_u03b1_746_, v_inst_747_, v_inst_748_, v_aig_749_, v_ref_750_, v_inv_boxed_752_);
lean_dec_ref(v_aig_749_);
lean_dec_ref(v_inst_748_);
lean_dec_ref(v_inst_747_);
return v_res_753_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_not___redArg(lean_object* v_ref_754_){
_start:
{
uint8_t v_invert_755_; 
v_invert_755_ = lean_ctor_get_uint8(v_ref_754_, sizeof(void*)*1);
if (v_invert_755_ == 0)
{
lean_object* v_gate_756_; lean_object* v___x_758_; uint8_t v_isShared_759_; uint8_t v_isSharedCheck_764_; 
v_gate_756_ = lean_ctor_get(v_ref_754_, 0);
v_isSharedCheck_764_ = !lean_is_exclusive(v_ref_754_);
if (v_isSharedCheck_764_ == 0)
{
v___x_758_ = v_ref_754_;
v_isShared_759_ = v_isSharedCheck_764_;
goto v_resetjp_757_;
}
else
{
lean_inc(v_gate_756_);
lean_dec(v_ref_754_);
v___x_758_ = lean_box(0);
v_isShared_759_ = v_isSharedCheck_764_;
goto v_resetjp_757_;
}
v_resetjp_757_:
{
uint8_t v___x_760_; lean_object* v___x_762_; 
v___x_760_ = 1;
if (v_isShared_759_ == 0)
{
v___x_762_ = v___x_758_;
goto v_reusejp_761_;
}
else
{
lean_object* v_reuseFailAlloc_763_; 
v_reuseFailAlloc_763_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_763_, 0, v_gate_756_);
v___x_762_ = v_reuseFailAlloc_763_;
goto v_reusejp_761_;
}
v_reusejp_761_:
{
lean_ctor_set_uint8(v___x_762_, sizeof(void*)*1, v___x_760_);
return v___x_762_;
}
}
}
else
{
lean_object* v_gate_765_; lean_object* v___x_767_; uint8_t v_isShared_768_; uint8_t v_isSharedCheck_773_; 
v_gate_765_ = lean_ctor_get(v_ref_754_, 0);
v_isSharedCheck_773_ = !lean_is_exclusive(v_ref_754_);
if (v_isSharedCheck_773_ == 0)
{
v___x_767_ = v_ref_754_;
v_isShared_768_ = v_isSharedCheck_773_;
goto v_resetjp_766_;
}
else
{
lean_inc(v_gate_765_);
lean_dec(v_ref_754_);
v___x_767_ = lean_box(0);
v_isShared_768_ = v_isSharedCheck_773_;
goto v_resetjp_766_;
}
v_resetjp_766_:
{
uint8_t v___x_769_; lean_object* v___x_771_; 
v___x_769_ = 0;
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
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_not(lean_object* v_00_u03b1_774_, lean_object* v_inst_775_, lean_object* v_inst_776_, lean_object* v_aig_777_, lean_object* v_ref_778_){
_start:
{
uint8_t v_invert_779_; 
v_invert_779_ = lean_ctor_get_uint8(v_ref_778_, sizeof(void*)*1);
if (v_invert_779_ == 0)
{
lean_object* v_gate_780_; lean_object* v___x_782_; uint8_t v_isShared_783_; uint8_t v_isSharedCheck_788_; 
v_gate_780_ = lean_ctor_get(v_ref_778_, 0);
v_isSharedCheck_788_ = !lean_is_exclusive(v_ref_778_);
if (v_isSharedCheck_788_ == 0)
{
v___x_782_ = v_ref_778_;
v_isShared_783_ = v_isSharedCheck_788_;
goto v_resetjp_781_;
}
else
{
lean_inc(v_gate_780_);
lean_dec(v_ref_778_);
v___x_782_ = lean_box(0);
v_isShared_783_ = v_isSharedCheck_788_;
goto v_resetjp_781_;
}
v_resetjp_781_:
{
uint8_t v___x_784_; lean_object* v___x_786_; 
v___x_784_ = 1;
if (v_isShared_783_ == 0)
{
v___x_786_ = v___x_782_;
goto v_reusejp_785_;
}
else
{
lean_object* v_reuseFailAlloc_787_; 
v_reuseFailAlloc_787_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_787_, 0, v_gate_780_);
v___x_786_ = v_reuseFailAlloc_787_;
goto v_reusejp_785_;
}
v_reusejp_785_:
{
lean_ctor_set_uint8(v___x_786_, sizeof(void*)*1, v___x_784_);
return v___x_786_;
}
}
}
else
{
lean_object* v_gate_789_; lean_object* v___x_791_; uint8_t v_isShared_792_; uint8_t v_isSharedCheck_797_; 
v_gate_789_ = lean_ctor_get(v_ref_778_, 0);
v_isSharedCheck_797_ = !lean_is_exclusive(v_ref_778_);
if (v_isSharedCheck_797_ == 0)
{
v___x_791_ = v_ref_778_;
v_isShared_792_ = v_isSharedCheck_797_;
goto v_resetjp_790_;
}
else
{
lean_inc(v_gate_789_);
lean_dec(v_ref_778_);
v___x_791_ = lean_box(0);
v_isShared_792_ = v_isSharedCheck_797_;
goto v_resetjp_790_;
}
v_resetjp_790_:
{
uint8_t v___x_793_; lean_object* v___x_795_; 
v___x_793_ = 0;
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
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_Ref_not___boxed(lean_object* v_00_u03b1_798_, lean_object* v_inst_799_, lean_object* v_inst_800_, lean_object* v_aig_801_, lean_object* v_ref_802_){
_start:
{
lean_object* v_res_803_; 
v_res_803_ = l_Std_Internal_Sat_AIG_Ref_not(v_00_u03b1_798_, v_inst_799_, v_inst_800_, v_aig_801_, v_ref_802_);
lean_dec_ref(v_aig_801_);
lean_dec_ref(v_inst_800_);
lean_dec_ref(v_inst_799_);
return v_res_803_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_cast___redArg(lean_object* v_input_804_){
_start:
{
lean_object* v_lhs_805_; lean_object* v_rhs_806_; lean_object* v___x_808_; uint8_t v_isShared_809_; uint8_t v_isSharedCheck_831_; 
v_lhs_805_ = lean_ctor_get(v_input_804_, 0);
v_rhs_806_ = lean_ctor_get(v_input_804_, 1);
v_isSharedCheck_831_ = !lean_is_exclusive(v_input_804_);
if (v_isSharedCheck_831_ == 0)
{
v___x_808_ = v_input_804_;
v_isShared_809_ = v_isSharedCheck_831_;
goto v_resetjp_807_;
}
else
{
lean_inc(v_rhs_806_);
lean_inc(v_lhs_805_);
lean_dec(v_input_804_);
v___x_808_ = lean_box(0);
v_isShared_809_ = v_isSharedCheck_831_;
goto v_resetjp_807_;
}
v_resetjp_807_:
{
lean_object* v_gate_810_; uint8_t v_invert_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_830_; 
v_gate_810_ = lean_ctor_get(v_lhs_805_, 0);
v_invert_811_ = lean_ctor_get_uint8(v_lhs_805_, sizeof(void*)*1);
v_isSharedCheck_830_ = !lean_is_exclusive(v_lhs_805_);
if (v_isSharedCheck_830_ == 0)
{
v___x_813_ = v_lhs_805_;
v_isShared_814_ = v_isSharedCheck_830_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_gate_810_);
lean_dec(v_lhs_805_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_830_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v_gate_815_; uint8_t v_invert_816_; lean_object* v___x_818_; uint8_t v_isShared_819_; uint8_t v_isSharedCheck_829_; 
v_gate_815_ = lean_ctor_get(v_rhs_806_, 0);
v_invert_816_ = lean_ctor_get_uint8(v_rhs_806_, sizeof(void*)*1);
v_isSharedCheck_829_ = !lean_is_exclusive(v_rhs_806_);
if (v_isSharedCheck_829_ == 0)
{
v___x_818_ = v_rhs_806_;
v_isShared_819_ = v_isSharedCheck_829_;
goto v_resetjp_817_;
}
else
{
lean_inc(v_gate_815_);
lean_dec(v_rhs_806_);
v___x_818_ = lean_box(0);
v_isShared_819_ = v_isSharedCheck_829_;
goto v_resetjp_817_;
}
v_resetjp_817_:
{
lean_object* v___x_821_; 
if (v_isShared_819_ == 0)
{
lean_ctor_set(v___x_818_, 0, v_gate_810_);
v___x_821_ = v___x_818_;
goto v_reusejp_820_;
}
else
{
lean_object* v_reuseFailAlloc_828_; 
v_reuseFailAlloc_828_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_828_, 0, v_gate_810_);
v___x_821_ = v_reuseFailAlloc_828_;
goto v_reusejp_820_;
}
v_reusejp_820_:
{
lean_object* v___x_823_; 
lean_ctor_set_uint8(v___x_821_, sizeof(void*)*1, v_invert_811_);
if (v_isShared_814_ == 0)
{
lean_ctor_set(v___x_813_, 0, v_gate_815_);
v___x_823_ = v___x_813_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_827_; 
v_reuseFailAlloc_827_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_827_, 0, v_gate_815_);
v___x_823_ = v_reuseFailAlloc_827_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
lean_object* v___x_825_; 
lean_ctor_set_uint8(v___x_823_, sizeof(void*)*1, v_invert_816_);
if (v_isShared_809_ == 0)
{
lean_ctor_set(v___x_808_, 1, v___x_823_);
lean_ctor_set(v___x_808_, 0, v___x_821_);
v___x_825_ = v___x_808_;
goto v_reusejp_824_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v___x_821_);
lean_ctor_set(v_reuseFailAlloc_826_, 1, v___x_823_);
v___x_825_ = v_reuseFailAlloc_826_;
goto v_reusejp_824_;
}
v_reusejp_824_:
{
return v___x_825_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_cast(lean_object* v_00_u03b1_832_, lean_object* v_inst_833_, lean_object* v_inst_834_, lean_object* v_aig1_835_, lean_object* v_aig2_836_, lean_object* v_input_837_, lean_object* v_h_838_){
_start:
{
lean_object* v_lhs_839_; lean_object* v_rhs_840_; lean_object* v___x_842_; uint8_t v_isShared_843_; uint8_t v_isSharedCheck_865_; 
v_lhs_839_ = lean_ctor_get(v_input_837_, 0);
v_rhs_840_ = lean_ctor_get(v_input_837_, 1);
v_isSharedCheck_865_ = !lean_is_exclusive(v_input_837_);
if (v_isSharedCheck_865_ == 0)
{
v___x_842_ = v_input_837_;
v_isShared_843_ = v_isSharedCheck_865_;
goto v_resetjp_841_;
}
else
{
lean_inc(v_rhs_840_);
lean_inc(v_lhs_839_);
lean_dec(v_input_837_);
v___x_842_ = lean_box(0);
v_isShared_843_ = v_isSharedCheck_865_;
goto v_resetjp_841_;
}
v_resetjp_841_:
{
lean_object* v_gate_844_; uint8_t v_invert_845_; lean_object* v___x_847_; uint8_t v_isShared_848_; uint8_t v_isSharedCheck_864_; 
v_gate_844_ = lean_ctor_get(v_lhs_839_, 0);
v_invert_845_ = lean_ctor_get_uint8(v_lhs_839_, sizeof(void*)*1);
v_isSharedCheck_864_ = !lean_is_exclusive(v_lhs_839_);
if (v_isSharedCheck_864_ == 0)
{
v___x_847_ = v_lhs_839_;
v_isShared_848_ = v_isSharedCheck_864_;
goto v_resetjp_846_;
}
else
{
lean_inc(v_gate_844_);
lean_dec(v_lhs_839_);
v___x_847_ = lean_box(0);
v_isShared_848_ = v_isSharedCheck_864_;
goto v_resetjp_846_;
}
v_resetjp_846_:
{
lean_object* v_gate_849_; uint8_t v_invert_850_; lean_object* v___x_852_; uint8_t v_isShared_853_; uint8_t v_isSharedCheck_863_; 
v_gate_849_ = lean_ctor_get(v_rhs_840_, 0);
v_invert_850_ = lean_ctor_get_uint8(v_rhs_840_, sizeof(void*)*1);
v_isSharedCheck_863_ = !lean_is_exclusive(v_rhs_840_);
if (v_isSharedCheck_863_ == 0)
{
v___x_852_ = v_rhs_840_;
v_isShared_853_ = v_isSharedCheck_863_;
goto v_resetjp_851_;
}
else
{
lean_inc(v_gate_849_);
lean_dec(v_rhs_840_);
v___x_852_ = lean_box(0);
v_isShared_853_ = v_isSharedCheck_863_;
goto v_resetjp_851_;
}
v_resetjp_851_:
{
lean_object* v___x_855_; 
if (v_isShared_853_ == 0)
{
lean_ctor_set(v___x_852_, 0, v_gate_844_);
v___x_855_ = v___x_852_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v_gate_844_);
v___x_855_ = v_reuseFailAlloc_862_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
lean_object* v___x_857_; 
lean_ctor_set_uint8(v___x_855_, sizeof(void*)*1, v_invert_845_);
if (v_isShared_848_ == 0)
{
lean_ctor_set(v___x_847_, 0, v_gate_849_);
v___x_857_ = v___x_847_;
goto v_reusejp_856_;
}
else
{
lean_object* v_reuseFailAlloc_861_; 
v_reuseFailAlloc_861_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_861_, 0, v_gate_849_);
v___x_857_ = v_reuseFailAlloc_861_;
goto v_reusejp_856_;
}
v_reusejp_856_:
{
lean_object* v___x_859_; 
lean_ctor_set_uint8(v___x_857_, sizeof(void*)*1, v_invert_850_);
if (v_isShared_843_ == 0)
{
lean_ctor_set(v___x_842_, 1, v___x_857_);
lean_ctor_set(v___x_842_, 0, v___x_855_);
v___x_859_ = v___x_842_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_860_, 1, v___x_857_);
v___x_859_ = v_reuseFailAlloc_860_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
return v___x_859_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_cast___boxed(lean_object* v_00_u03b1_866_, lean_object* v_inst_867_, lean_object* v_inst_868_, lean_object* v_aig1_869_, lean_object* v_aig2_870_, lean_object* v_input_871_, lean_object* v_h_872_){
_start:
{
lean_object* v_res_873_; 
v_res_873_ = l_Std_Internal_Sat_AIG_BinaryInput_cast(v_00_u03b1_866_, v_inst_867_, v_inst_868_, v_aig1_869_, v_aig2_870_, v_input_871_, v_h_872_);
lean_dec_ref(v_aig2_870_);
lean_dec_ref(v_aig1_869_);
lean_dec_ref(v_inst_868_);
lean_dec_ref(v_inst_867_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_invert___redArg(lean_object* v_input_874_, uint8_t v_linv_875_, uint8_t v_rinv_876_){
_start:
{
lean_object* v___y_878_; lean_object* v___y_879_; lean_object* v___y_884_; lean_object* v___y_885_; lean_object* v_lhs_889_; lean_object* v_rhs_890_; lean_object* v___y_892_; lean_object* v_gate_898_; uint8_t v_invert_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_911_; 
v_lhs_889_ = lean_ctor_get(v_input_874_, 0);
lean_inc_ref(v_lhs_889_);
v_rhs_890_ = lean_ctor_get(v_input_874_, 1);
lean_inc_ref(v_rhs_890_);
lean_dec_ref(v_input_874_);
v_gate_898_ = lean_ctor_get(v_lhs_889_, 0);
v_invert_899_ = lean_ctor_get_uint8(v_lhs_889_, sizeof(void*)*1);
v_isSharedCheck_911_ = !lean_is_exclusive(v_lhs_889_);
if (v_isSharedCheck_911_ == 0)
{
v___x_901_ = v_lhs_889_;
v_isShared_902_ = v_isSharedCheck_911_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_gate_898_);
lean_dec(v_lhs_889_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_911_;
goto v_resetjp_900_;
}
v___jp_877_:
{
uint8_t v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; 
v___x_880_ = 0;
v___x_881_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_881_, 0, v___y_879_);
lean_ctor_set_uint8(v___x_881_, sizeof(void*)*1, v___x_880_);
v___x_882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_882_, 0, v___y_878_);
lean_ctor_set(v___x_882_, 1, v___x_881_);
return v___x_882_;
}
v___jp_883_:
{
uint8_t v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; 
v___x_886_ = 1;
v___x_887_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_887_, 0, v___y_885_);
lean_ctor_set_uint8(v___x_887_, sizeof(void*)*1, v___x_886_);
v___x_888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_888_, 0, v___y_884_);
lean_ctor_set(v___x_888_, 1, v___x_887_);
return v___x_888_;
}
v___jp_891_:
{
uint8_t v_invert_893_; 
v_invert_893_ = lean_ctor_get_uint8(v_rhs_890_, sizeof(void*)*1);
if (v_invert_893_ == 0)
{
if (v_rinv_876_ == 0)
{
lean_object* v_gate_894_; 
v_gate_894_ = lean_ctor_get(v_rhs_890_, 0);
lean_inc(v_gate_894_);
lean_dec_ref(v_rhs_890_);
v___y_878_ = v___y_892_;
v___y_879_ = v_gate_894_;
goto v___jp_877_;
}
else
{
lean_object* v_gate_895_; 
v_gate_895_ = lean_ctor_get(v_rhs_890_, 0);
lean_inc(v_gate_895_);
lean_dec_ref(v_rhs_890_);
v___y_884_ = v___y_892_;
v___y_885_ = v_gate_895_;
goto v___jp_883_;
}
}
else
{
if (v_rinv_876_ == 0)
{
lean_object* v_gate_896_; 
v_gate_896_ = lean_ctor_get(v_rhs_890_, 0);
lean_inc(v_gate_896_);
lean_dec_ref(v_rhs_890_);
v___y_884_ = v___y_892_;
v___y_885_ = v_gate_896_;
goto v___jp_883_;
}
else
{
lean_object* v_gate_897_; 
v_gate_897_ = lean_ctor_get(v_rhs_890_, 0);
lean_inc(v_gate_897_);
lean_dec_ref(v_rhs_890_);
v___y_878_ = v___y_892_;
v___y_879_ = v_gate_897_;
goto v___jp_877_;
}
}
}
v_resetjp_900_:
{
if (v_invert_899_ == 0)
{
if (v_linv_875_ == 0)
{
lean_del_object(v___x_901_);
goto v___jp_908_;
}
else
{
goto v___jp_903_;
}
}
else
{
if (v_linv_875_ == 0)
{
goto v___jp_903_;
}
else
{
lean_del_object(v___x_901_);
goto v___jp_908_;
}
}
v___jp_903_:
{
uint8_t v___x_904_; lean_object* v___x_906_; 
v___x_904_ = 1;
if (v_isShared_902_ == 0)
{
v___x_906_ = v___x_901_;
goto v_reusejp_905_;
}
else
{
lean_object* v_reuseFailAlloc_907_; 
v_reuseFailAlloc_907_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_907_, 0, v_gate_898_);
v___x_906_ = v_reuseFailAlloc_907_;
goto v_reusejp_905_;
}
v_reusejp_905_:
{
lean_ctor_set_uint8(v___x_906_, sizeof(void*)*1, v___x_904_);
v___y_892_ = v___x_906_;
goto v___jp_891_;
}
}
v___jp_908_:
{
uint8_t v___x_909_; lean_object* v___x_910_; 
v___x_909_ = 0;
v___x_910_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_910_, 0, v_gate_898_);
lean_ctor_set_uint8(v___x_910_, sizeof(void*)*1, v___x_909_);
v___y_892_ = v___x_910_;
goto v___jp_891_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_invert___redArg___boxed(lean_object* v_input_912_, lean_object* v_linv_913_, lean_object* v_rinv_914_){
_start:
{
uint8_t v_linv_boxed_915_; uint8_t v_rinv_boxed_916_; lean_object* v_res_917_; 
v_linv_boxed_915_ = lean_unbox(v_linv_913_);
v_rinv_boxed_916_ = lean_unbox(v_rinv_914_);
v_res_917_ = l_Std_Internal_Sat_AIG_BinaryInput_invert___redArg(v_input_912_, v_linv_boxed_915_, v_rinv_boxed_916_);
return v_res_917_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_invert(lean_object* v_00_u03b1_918_, lean_object* v_inst_919_, lean_object* v_inst_920_, lean_object* v_aig_921_, lean_object* v_input_922_, uint8_t v_linv_923_, uint8_t v_rinv_924_){
_start:
{
lean_object* v___y_926_; lean_object* v___y_927_; lean_object* v___y_932_; lean_object* v___y_933_; lean_object* v_lhs_937_; lean_object* v_rhs_938_; lean_object* v___y_940_; lean_object* v_gate_946_; uint8_t v_invert_947_; lean_object* v___x_949_; uint8_t v_isShared_950_; uint8_t v_isSharedCheck_959_; 
v_lhs_937_ = lean_ctor_get(v_input_922_, 0);
lean_inc_ref(v_lhs_937_);
v_rhs_938_ = lean_ctor_get(v_input_922_, 1);
lean_inc_ref(v_rhs_938_);
lean_dec_ref(v_input_922_);
v_gate_946_ = lean_ctor_get(v_lhs_937_, 0);
v_invert_947_ = lean_ctor_get_uint8(v_lhs_937_, sizeof(void*)*1);
v_isSharedCheck_959_ = !lean_is_exclusive(v_lhs_937_);
if (v_isSharedCheck_959_ == 0)
{
v___x_949_ = v_lhs_937_;
v_isShared_950_ = v_isSharedCheck_959_;
goto v_resetjp_948_;
}
else
{
lean_inc(v_gate_946_);
lean_dec(v_lhs_937_);
v___x_949_ = lean_box(0);
v_isShared_950_ = v_isSharedCheck_959_;
goto v_resetjp_948_;
}
v___jp_925_:
{
uint8_t v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_928_ = 0;
v___x_929_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_929_, 0, v___y_927_);
lean_ctor_set_uint8(v___x_929_, sizeof(void*)*1, v___x_928_);
v___x_930_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_930_, 0, v___y_926_);
lean_ctor_set(v___x_930_, 1, v___x_929_);
return v___x_930_;
}
v___jp_931_:
{
uint8_t v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; 
v___x_934_ = 1;
v___x_935_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_935_, 0, v___y_933_);
lean_ctor_set_uint8(v___x_935_, sizeof(void*)*1, v___x_934_);
v___x_936_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_936_, 0, v___y_932_);
lean_ctor_set(v___x_936_, 1, v___x_935_);
return v___x_936_;
}
v___jp_939_:
{
uint8_t v_invert_941_; 
v_invert_941_ = lean_ctor_get_uint8(v_rhs_938_, sizeof(void*)*1);
if (v_invert_941_ == 0)
{
if (v_rinv_924_ == 0)
{
lean_object* v_gate_942_; 
v_gate_942_ = lean_ctor_get(v_rhs_938_, 0);
lean_inc(v_gate_942_);
lean_dec_ref(v_rhs_938_);
v___y_926_ = v___y_940_;
v___y_927_ = v_gate_942_;
goto v___jp_925_;
}
else
{
lean_object* v_gate_943_; 
v_gate_943_ = lean_ctor_get(v_rhs_938_, 0);
lean_inc(v_gate_943_);
lean_dec_ref(v_rhs_938_);
v___y_932_ = v___y_940_;
v___y_933_ = v_gate_943_;
goto v___jp_931_;
}
}
else
{
if (v_rinv_924_ == 0)
{
lean_object* v_gate_944_; 
v_gate_944_ = lean_ctor_get(v_rhs_938_, 0);
lean_inc(v_gate_944_);
lean_dec_ref(v_rhs_938_);
v___y_932_ = v___y_940_;
v___y_933_ = v_gate_944_;
goto v___jp_931_;
}
else
{
lean_object* v_gate_945_; 
v_gate_945_ = lean_ctor_get(v_rhs_938_, 0);
lean_inc(v_gate_945_);
lean_dec_ref(v_rhs_938_);
v___y_926_ = v___y_940_;
v___y_927_ = v_gate_945_;
goto v___jp_925_;
}
}
}
v_resetjp_948_:
{
if (v_invert_947_ == 0)
{
if (v_linv_923_ == 0)
{
lean_del_object(v___x_949_);
goto v___jp_956_;
}
else
{
goto v___jp_951_;
}
}
else
{
if (v_linv_923_ == 0)
{
goto v___jp_951_;
}
else
{
lean_del_object(v___x_949_);
goto v___jp_956_;
}
}
v___jp_951_:
{
uint8_t v___x_952_; lean_object* v___x_954_; 
v___x_952_ = 1;
if (v_isShared_950_ == 0)
{
v___x_954_ = v___x_949_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v_gate_946_);
v___x_954_ = v_reuseFailAlloc_955_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
lean_ctor_set_uint8(v___x_954_, sizeof(void*)*1, v___x_952_);
v___y_940_ = v___x_954_;
goto v___jp_939_;
}
}
v___jp_956_:
{
uint8_t v___x_957_; lean_object* v___x_958_; 
v___x_957_ = 0;
v___x_958_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_958_, 0, v_gate_946_);
lean_ctor_set_uint8(v___x_958_, sizeof(void*)*1, v___x_957_);
v___y_940_ = v___x_958_;
goto v___jp_939_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_BinaryInput_invert___boxed(lean_object* v_00_u03b1_960_, lean_object* v_inst_961_, lean_object* v_inst_962_, lean_object* v_aig_963_, lean_object* v_input_964_, lean_object* v_linv_965_, lean_object* v_rinv_966_){
_start:
{
uint8_t v_linv_boxed_967_; uint8_t v_rinv_boxed_968_; lean_object* v_res_969_; 
v_linv_boxed_967_ = lean_unbox(v_linv_965_);
v_rinv_boxed_968_ = lean_unbox(v_rinv_966_);
v_res_969_ = l_Std_Internal_Sat_AIG_BinaryInput_invert(v_00_u03b1_960_, v_inst_961_, v_inst_962_, v_aig_963_, v_input_964_, v_linv_boxed_967_, v_rinv_boxed_968_);
lean_dec_ref(v_aig_963_);
lean_dec_ref(v_inst_962_);
lean_dec_ref(v_inst_961_);
return v_res_969_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_TernaryInput_cast___redArg(lean_object* v_input_970_){
_start:
{
lean_object* v_discr_971_; lean_object* v_lhs_972_; lean_object* v_rhs_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_1007_; 
v_discr_971_ = lean_ctor_get(v_input_970_, 0);
v_lhs_972_ = lean_ctor_get(v_input_970_, 1);
v_rhs_973_ = lean_ctor_get(v_input_970_, 2);
v_isSharedCheck_1007_ = !lean_is_exclusive(v_input_970_);
if (v_isSharedCheck_1007_ == 0)
{
v___x_975_ = v_input_970_;
v_isShared_976_ = v_isSharedCheck_1007_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_rhs_973_);
lean_inc(v_lhs_972_);
lean_inc(v_discr_971_);
lean_dec(v_input_970_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_1007_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v_gate_977_; uint8_t v_invert_978_; lean_object* v___x_980_; uint8_t v_isShared_981_; uint8_t v_isSharedCheck_1006_; 
v_gate_977_ = lean_ctor_get(v_discr_971_, 0);
v_invert_978_ = lean_ctor_get_uint8(v_discr_971_, sizeof(void*)*1);
v_isSharedCheck_1006_ = !lean_is_exclusive(v_discr_971_);
if (v_isSharedCheck_1006_ == 0)
{
v___x_980_ = v_discr_971_;
v_isShared_981_ = v_isSharedCheck_1006_;
goto v_resetjp_979_;
}
else
{
lean_inc(v_gate_977_);
lean_dec(v_discr_971_);
v___x_980_ = lean_box(0);
v_isShared_981_ = v_isSharedCheck_1006_;
goto v_resetjp_979_;
}
v_resetjp_979_:
{
lean_object* v_gate_982_; uint8_t v_invert_983_; lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_1005_; 
v_gate_982_ = lean_ctor_get(v_lhs_972_, 0);
v_invert_983_ = lean_ctor_get_uint8(v_lhs_972_, sizeof(void*)*1);
v_isSharedCheck_1005_ = !lean_is_exclusive(v_lhs_972_);
if (v_isSharedCheck_1005_ == 0)
{
v___x_985_ = v_lhs_972_;
v_isShared_986_ = v_isSharedCheck_1005_;
goto v_resetjp_984_;
}
else
{
lean_inc(v_gate_982_);
lean_dec(v_lhs_972_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_1005_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
lean_object* v_gate_987_; uint8_t v_invert_988_; lean_object* v___x_990_; uint8_t v_isShared_991_; uint8_t v_isSharedCheck_1004_; 
v_gate_987_ = lean_ctor_get(v_rhs_973_, 0);
v_invert_988_ = lean_ctor_get_uint8(v_rhs_973_, sizeof(void*)*1);
v_isSharedCheck_1004_ = !lean_is_exclusive(v_rhs_973_);
if (v_isSharedCheck_1004_ == 0)
{
v___x_990_ = v_rhs_973_;
v_isShared_991_ = v_isSharedCheck_1004_;
goto v_resetjp_989_;
}
else
{
lean_inc(v_gate_987_);
lean_dec(v_rhs_973_);
v___x_990_ = lean_box(0);
v_isShared_991_ = v_isSharedCheck_1004_;
goto v_resetjp_989_;
}
v_resetjp_989_:
{
lean_object* v___x_993_; 
if (v_isShared_991_ == 0)
{
lean_ctor_set(v___x_990_, 0, v_gate_977_);
v___x_993_ = v___x_990_;
goto v_reusejp_992_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_gate_977_);
v___x_993_ = v_reuseFailAlloc_1003_;
goto v_reusejp_992_;
}
v_reusejp_992_:
{
lean_object* v___x_995_; 
lean_ctor_set_uint8(v___x_993_, sizeof(void*)*1, v_invert_978_);
if (v_isShared_986_ == 0)
{
v___x_995_ = v___x_985_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v_gate_982_);
lean_ctor_set_uint8(v_reuseFailAlloc_1002_, sizeof(void*)*1, v_invert_983_);
v___x_995_ = v_reuseFailAlloc_1002_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
lean_object* v___x_997_; 
if (v_isShared_981_ == 0)
{
lean_ctor_set(v___x_980_, 0, v_gate_987_);
v___x_997_ = v___x_980_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_1001_; 
v_reuseFailAlloc_1001_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1001_, 0, v_gate_987_);
v___x_997_ = v_reuseFailAlloc_1001_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
lean_object* v___x_999_; 
lean_ctor_set_uint8(v___x_997_, sizeof(void*)*1, v_invert_988_);
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 2, v___x_997_);
lean_ctor_set(v___x_975_, 1, v___x_995_);
lean_ctor_set(v___x_975_, 0, v___x_993_);
v___x_999_ = v___x_975_;
goto v_reusejp_998_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v___x_993_);
lean_ctor_set(v_reuseFailAlloc_1000_, 1, v___x_995_);
lean_ctor_set(v_reuseFailAlloc_1000_, 2, v___x_997_);
v___x_999_ = v_reuseFailAlloc_1000_;
goto v_reusejp_998_;
}
v_reusejp_998_:
{
return v___x_999_;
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
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_TernaryInput_cast(lean_object* v_00_u03b1_1008_, lean_object* v_inst_1009_, lean_object* v_inst_1010_, lean_object* v_aig1_1011_, lean_object* v_aig2_1012_, lean_object* v_input_1013_, lean_object* v_h_1014_){
_start:
{
lean_object* v_discr_1015_; lean_object* v_lhs_1016_; lean_object* v_rhs_1017_; lean_object* v___x_1019_; uint8_t v_isShared_1020_; uint8_t v_isSharedCheck_1051_; 
v_discr_1015_ = lean_ctor_get(v_input_1013_, 0);
v_lhs_1016_ = lean_ctor_get(v_input_1013_, 1);
v_rhs_1017_ = lean_ctor_get(v_input_1013_, 2);
v_isSharedCheck_1051_ = !lean_is_exclusive(v_input_1013_);
if (v_isSharedCheck_1051_ == 0)
{
v___x_1019_ = v_input_1013_;
v_isShared_1020_ = v_isSharedCheck_1051_;
goto v_resetjp_1018_;
}
else
{
lean_inc(v_rhs_1017_);
lean_inc(v_lhs_1016_);
lean_inc(v_discr_1015_);
lean_dec(v_input_1013_);
v___x_1019_ = lean_box(0);
v_isShared_1020_ = v_isSharedCheck_1051_;
goto v_resetjp_1018_;
}
v_resetjp_1018_:
{
lean_object* v_gate_1021_; uint8_t v_invert_1022_; lean_object* v___x_1024_; uint8_t v_isShared_1025_; uint8_t v_isSharedCheck_1050_; 
v_gate_1021_ = lean_ctor_get(v_discr_1015_, 0);
v_invert_1022_ = lean_ctor_get_uint8(v_discr_1015_, sizeof(void*)*1);
v_isSharedCheck_1050_ = !lean_is_exclusive(v_discr_1015_);
if (v_isSharedCheck_1050_ == 0)
{
v___x_1024_ = v_discr_1015_;
v_isShared_1025_ = v_isSharedCheck_1050_;
goto v_resetjp_1023_;
}
else
{
lean_inc(v_gate_1021_);
lean_dec(v_discr_1015_);
v___x_1024_ = lean_box(0);
v_isShared_1025_ = v_isSharedCheck_1050_;
goto v_resetjp_1023_;
}
v_resetjp_1023_:
{
lean_object* v_gate_1026_; uint8_t v_invert_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1049_; 
v_gate_1026_ = lean_ctor_get(v_lhs_1016_, 0);
v_invert_1027_ = lean_ctor_get_uint8(v_lhs_1016_, sizeof(void*)*1);
v_isSharedCheck_1049_ = !lean_is_exclusive(v_lhs_1016_);
if (v_isSharedCheck_1049_ == 0)
{
v___x_1029_ = v_lhs_1016_;
v_isShared_1030_ = v_isSharedCheck_1049_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_gate_1026_);
lean_dec(v_lhs_1016_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1049_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
lean_object* v_gate_1031_; uint8_t v_invert_1032_; lean_object* v___x_1034_; uint8_t v_isShared_1035_; uint8_t v_isSharedCheck_1048_; 
v_gate_1031_ = lean_ctor_get(v_rhs_1017_, 0);
v_invert_1032_ = lean_ctor_get_uint8(v_rhs_1017_, sizeof(void*)*1);
v_isSharedCheck_1048_ = !lean_is_exclusive(v_rhs_1017_);
if (v_isSharedCheck_1048_ == 0)
{
v___x_1034_ = v_rhs_1017_;
v_isShared_1035_ = v_isSharedCheck_1048_;
goto v_resetjp_1033_;
}
else
{
lean_inc(v_gate_1031_);
lean_dec(v_rhs_1017_);
v___x_1034_ = lean_box(0);
v_isShared_1035_ = v_isSharedCheck_1048_;
goto v_resetjp_1033_;
}
v_resetjp_1033_:
{
lean_object* v___x_1037_; 
if (v_isShared_1035_ == 0)
{
lean_ctor_set(v___x_1034_, 0, v_gate_1021_);
v___x_1037_ = v___x_1034_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1047_; 
v_reuseFailAlloc_1047_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1047_, 0, v_gate_1021_);
v___x_1037_ = v_reuseFailAlloc_1047_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
lean_object* v___x_1039_; 
lean_ctor_set_uint8(v___x_1037_, sizeof(void*)*1, v_invert_1022_);
if (v_isShared_1030_ == 0)
{
v___x_1039_ = v___x_1029_;
goto v_reusejp_1038_;
}
else
{
lean_object* v_reuseFailAlloc_1046_; 
v_reuseFailAlloc_1046_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1046_, 0, v_gate_1026_);
lean_ctor_set_uint8(v_reuseFailAlloc_1046_, sizeof(void*)*1, v_invert_1027_);
v___x_1039_ = v_reuseFailAlloc_1046_;
goto v_reusejp_1038_;
}
v_reusejp_1038_:
{
lean_object* v___x_1041_; 
if (v_isShared_1025_ == 0)
{
lean_ctor_set(v___x_1024_, 0, v_gate_1031_);
v___x_1041_ = v___x_1024_;
goto v_reusejp_1040_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v_gate_1031_);
v___x_1041_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1040_;
}
v_reusejp_1040_:
{
lean_object* v___x_1043_; 
lean_ctor_set_uint8(v___x_1041_, sizeof(void*)*1, v_invert_1032_);
if (v_isShared_1020_ == 0)
{
lean_ctor_set(v___x_1019_, 2, v___x_1041_);
lean_ctor_set(v___x_1019_, 1, v___x_1039_);
lean_ctor_set(v___x_1019_, 0, v___x_1037_);
v___x_1043_ = v___x_1019_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v___x_1037_);
lean_ctor_set(v_reuseFailAlloc_1044_, 1, v___x_1039_);
lean_ctor_set(v_reuseFailAlloc_1044_, 2, v___x_1041_);
v___x_1043_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
return v___x_1043_;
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
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_TernaryInput_cast___boxed(lean_object* v_00_u03b1_1052_, lean_object* v_inst_1053_, lean_object* v_inst_1054_, lean_object* v_aig1_1055_, lean_object* v_aig2_1056_, lean_object* v_input_1057_, lean_object* v_h_1058_){
_start:
{
lean_object* v_res_1059_; 
v_res_1059_ = l_Std_Internal_Sat_AIG_TernaryInput_cast(v_00_u03b1_1052_, v_inst_1053_, v_inst_1054_, v_aig1_1055_, v_aig2_1056_, v_input_1057_, v_h_1058_);
lean_dec_ref(v_aig2_1056_);
lean_dec_ref(v_aig1_1055_);
lean_dec_ref(v_inst_1054_);
lean_dec_ref(v_inst_1053_);
return v_res_1059_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle(uint8_t v_isInv_1062_){
_start:
{
if (v_isInv_1062_ == 0)
{
lean_object* v___x_1063_; 
v___x_1063_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle___closed__0));
return v___x_1063_;
}
else
{
lean_object* v___x_1064_; 
v___x_1064_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle___closed__1));
return v___x_1064_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle___boxed(lean_object* v_isInv_1065_){
_start:
{
uint8_t v_isInv_boxed_1066_; lean_object* v_res_1067_; 
v_isInv_boxed_1066_ = lean_unbox(v_isInv_1065_);
v_res_1067_ = l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle(v_isInv_boxed_1066_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___redArg(lean_object* v_acc_1072_, lean_object* v_decls_1073_, lean_object* v_idx_1074_, lean_object* v_a_1075_){
_start:
{
lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___f_1078_; lean_object* v___f_1079_; uint8_t v___x_1080_; 
v___x_1076_ = lean_array_get_size(v_decls_1073_);
v___x_1077_ = lean_alloc_closure((void*)(l_instDecidableEqFin___boxed), 3, 1);
lean_closure_set(v___x_1077_, 0, v___x_1076_);
v___f_1078_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1078_, 0, v___x_1077_);
v___f_1079_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__0));
lean_inc(v_idx_1074_);
lean_inc_ref(v___f_1078_);
v___x_1080_ = l_Std_DHashMap_Internal_Raw_u2080_contains___redArg(v___f_1078_, v___f_1079_, v_a_1075_, v_idx_1074_);
if (v___x_1080_ == 0)
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___x_1081_ = lean_box(0);
lean_inc(v_idx_1074_);
v___x_1082_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___redArg(v___f_1078_, v___f_1079_, v_a_1075_, v_idx_1074_, v___x_1081_);
v___x_1083_ = lean_array_fget_borrowed(v_decls_1073_, v_idx_1074_);
if (lean_obj_tag(v___x_1083_) == 2)
{
lean_object* v_l_1084_; lean_object* v_r_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___y_1089_; uint8_t v___y_1090_; uint8_t v___y_1091_; uint8_t v___y_1115_; lean_object* v___x_1121_; lean_object* v___x_1122_; uint8_t v___x_1123_; 
v_l_1084_ = lean_ctor_get(v___x_1083_, 0);
v_r_1085_ = lean_ctor_get(v___x_1083_, 1);
v___x_1086_ = lean_unsigned_to_nat(1u);
v___x_1087_ = lean_nat_shiftr(v_l_1084_, v___x_1086_);
v___x_1121_ = lean_nat_land(v___x_1086_, v_l_1084_);
v___x_1122_ = lean_unsigned_to_nat(0u);
v___x_1123_ = lean_nat_dec_eq(v___x_1121_, v___x_1122_);
lean_dec(v___x_1121_);
if (v___x_1123_ == 0)
{
uint8_t v___x_1124_; 
v___x_1124_ = 1;
v___y_1115_ = v___x_1124_;
goto v___jp_1114_;
}
else
{
v___y_1115_ = v___x_1080_;
goto v___jp_1114_;
}
v___jp_1088_:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v_fst_1111_; lean_object* v_snd_1112_; 
v___x_1092_ = l_Nat_reprFast(v_idx_1074_);
lean_dec(v_idx_1074_);
v___x_1093_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__1));
lean_inc_ref(v___x_1092_);
v___x_1094_ = lean_string_append(v___x_1092_, v___x_1093_);
v___x_1095_ = l_Nat_reprFast(v___x_1087_);
v___x_1096_ = lean_string_append(v___x_1094_, v___x_1095_);
lean_dec_ref(v___x_1095_);
v___x_1097_ = l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle(v___y_1090_);
v___x_1098_ = lean_string_append(v___x_1096_, v___x_1097_);
lean_dec_ref(v___x_1097_);
v___x_1099_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__2));
v___x_1100_ = lean_string_append(v___x_1098_, v___x_1099_);
v___x_1101_ = lean_string_append(v___x_1100_, v___x_1092_);
lean_dec_ref(v___x_1092_);
v___x_1102_ = lean_string_append(v___x_1101_, v___x_1093_);
v___x_1103_ = l_Nat_reprFast(v___y_1089_);
v___x_1104_ = lean_string_append(v___x_1102_, v___x_1103_);
lean_dec_ref(v___x_1103_);
v___x_1105_ = l_Std_Internal_Sat_AIG_toGraphviz_invEdgeStyle(v___y_1091_);
v___x_1106_ = lean_string_append(v___x_1104_, v___x_1105_);
lean_dec_ref(v___x_1105_);
v___x_1107_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___closed__3));
v___x_1108_ = lean_string_append(v___x_1106_, v___x_1107_);
v___x_1109_ = lean_string_append(v_acc_1072_, v___x_1108_);
lean_dec_ref(v___x_1108_);
v___x_1110_ = l_Std_Internal_Sat_AIG_toGraphviz_go___redArg(v___x_1109_, v_decls_1073_, v___x_1087_, v___x_1082_);
v_fst_1111_ = lean_ctor_get(v___x_1110_, 0);
lean_inc(v_fst_1111_);
v_snd_1112_ = lean_ctor_get(v___x_1110_, 1);
lean_inc(v_snd_1112_);
lean_dec_ref(v___x_1110_);
v_acc_1072_ = v_fst_1111_;
v_idx_1074_ = v___y_1089_;
v_a_1075_ = v_snd_1112_;
goto _start;
}
v___jp_1114_:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; uint8_t v___x_1119_; 
v___x_1116_ = lean_nat_shiftr(v_r_1085_, v___x_1086_);
v___x_1117_ = lean_nat_land(v___x_1086_, v_r_1085_);
v___x_1118_ = lean_unsigned_to_nat(0u);
v___x_1119_ = lean_nat_dec_eq(v___x_1117_, v___x_1118_);
lean_dec(v___x_1117_);
if (v___x_1119_ == 0)
{
uint8_t v___x_1120_; 
v___x_1120_ = 1;
v___y_1089_ = v___x_1116_;
v___y_1090_ = v___y_1115_;
v___y_1091_ = v___x_1120_;
goto v___jp_1088_;
}
else
{
v___y_1089_ = v___x_1116_;
v___y_1090_ = v___y_1115_;
v___y_1091_ = v___x_1080_;
goto v___jp_1088_;
}
}
}
else
{
lean_object* v___x_1125_; 
lean_dec(v_idx_1074_);
v___x_1125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1125_, 0, v_acc_1072_);
lean_ctor_set(v___x_1125_, 1, v___x_1082_);
return v___x_1125_;
}
}
else
{
lean_object* v___x_1126_; 
lean_dec_ref(v___f_1078_);
lean_dec(v_idx_1074_);
v___x_1126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1126_, 0, v_acc_1072_);
lean_ctor_set(v___x_1126_, 1, v_a_1075_);
return v___x_1126_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___redArg___boxed(lean_object* v_acc_1127_, lean_object* v_decls_1128_, lean_object* v_idx_1129_, lean_object* v_a_1130_){
_start:
{
lean_object* v_res_1131_; 
v_res_1131_ = l_Std_Internal_Sat_AIG_toGraphviz_go___redArg(v_acc_1127_, v_decls_1128_, v_idx_1129_, v_a_1130_);
lean_dec_ref(v_decls_1128_);
return v_res_1131_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go(lean_object* v_00_u03b1_1132_, lean_object* v_inst_1133_, lean_object* v_inst_1134_, lean_object* v_inst_1135_, lean_object* v_acc_1136_, lean_object* v_decls_1137_, lean_object* v_hinv_1138_, lean_object* v_idx_1139_, lean_object* v_hidx_1140_, lean_object* v_a_1141_){
_start:
{
lean_object* v___x_1142_; 
v___x_1142_ = l_Std_Internal_Sat_AIG_toGraphviz_go___redArg(v_acc_1136_, v_decls_1137_, v_idx_1139_, v_a_1141_);
return v___x_1142_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_go___boxed(lean_object* v_00_u03b1_1143_, lean_object* v_inst_1144_, lean_object* v_inst_1145_, lean_object* v_inst_1146_, lean_object* v_acc_1147_, lean_object* v_decls_1148_, lean_object* v_hinv_1149_, lean_object* v_idx_1150_, lean_object* v_hidx_1151_, lean_object* v_a_1152_){
_start:
{
lean_object* v_res_1153_; 
v_res_1153_ = l_Std_Internal_Sat_AIG_toGraphviz_go(v_00_u03b1_1143_, v_inst_1144_, v_inst_1145_, v_inst_1146_, v_acc_1147_, v_decls_1148_, v_hinv_1149_, v_idx_1150_, v_hidx_1151_, v_a_1152_);
lean_dec_ref(v_decls_1148_);
lean_dec_ref(v_inst_1146_);
lean_dec_ref(v_inst_1145_);
lean_dec_ref(v_inst_1144_);
return v_res_1153_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg(lean_object* v_inst_1159_, lean_object* v_decls_1160_, lean_object* v_idx_1161_){
_start:
{
lean_object* v___x_1162_; 
v___x_1162_ = lean_array_fget_borrowed(v_decls_1160_, v_idx_1161_);
switch(lean_obj_tag(v___x_1162_))
{
case 0:
{
lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; 
lean_dec_ref(v_inst_1159_);
v___x_1163_ = l_Nat_reprFast(v_idx_1161_);
v___x_1164_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__0));
v___x_1165_ = lean_string_append(v___x_1163_, v___x_1164_);
v___x_1166_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__1));
v___x_1167_ = lean_string_append(v___x_1165_, v___x_1166_);
v___x_1168_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__2));
v___x_1169_ = lean_string_append(v___x_1167_, v___x_1168_);
return v___x_1169_;
}
case 1:
{
lean_object* v_idx_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; 
v_idx_1170_ = lean_ctor_get(v___x_1162_, 0);
v___x_1171_ = l_Nat_reprFast(v_idx_1161_);
v___x_1172_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__0));
v___x_1173_ = lean_string_append(v___x_1171_, v___x_1172_);
lean_inc(v_idx_1170_);
v___x_1174_ = lean_apply_1(v_inst_1159_, v_idx_1170_);
v___x_1175_ = lean_string_append(v___x_1173_, v___x_1174_);
lean_dec_ref(v___x_1174_);
v___x_1176_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__3));
v___x_1177_ = lean_string_append(v___x_1175_, v___x_1176_);
return v___x_1177_;
}
default: 
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; 
lean_dec_ref(v_inst_1159_);
v___x_1178_ = l_Nat_reprFast(v_idx_1161_);
v___x_1179_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__0));
lean_inc_ref(v___x_1178_);
v___x_1180_ = lean_string_append(v___x_1178_, v___x_1179_);
v___x_1181_ = lean_string_append(v___x_1180_, v___x_1178_);
lean_dec_ref(v___x_1178_);
v___x_1182_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___closed__4));
v___x_1183_ = lean_string_append(v___x_1181_, v___x_1182_);
return v___x_1183_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg___boxed(lean_object* v_inst_1184_, lean_object* v_decls_1185_, lean_object* v_idx_1186_){
_start:
{
lean_object* v_res_1187_; 
v_res_1187_ = l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg(v_inst_1184_, v_decls_1185_, v_idx_1186_);
lean_dec(v_idx_1186_);
lean_dec_ref(v_decls_1185_);
return v_res_1187_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString(lean_object* v_00_u03b1_1188_, lean_object* v_inst_1189_, lean_object* v_inst_1190_, lean_object* v_inst_1191_, lean_object* v_decls_1192_, lean_object* v_idx_1193_){
_start:
{
lean_object* v___x_1194_; 
v___x_1194_ = l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg(v_inst_1190_, v_decls_1192_, v_idx_1193_);
return v___x_1194_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___boxed(lean_object* v_00_u03b1_1195_, lean_object* v_inst_1196_, lean_object* v_inst_1197_, lean_object* v_inst_1198_, lean_object* v_decls_1199_, lean_object* v_idx_1200_){
_start:
{
lean_object* v_res_1201_; 
v_res_1201_ = l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString(v_00_u03b1_1195_, v_inst_1196_, v_inst_1197_, v_inst_1198_, v_decls_1199_, v_idx_1200_);
lean_dec(v_idx_1200_);
lean_dec_ref(v_decls_1199_);
lean_dec_ref(v_inst_1198_);
lean_dec_ref(v_inst_1196_);
return v_res_1201_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__0(lean_object* v_inst_1202_, lean_object* v_decls_1203_, lean_object* v_x1_1204_, lean_object* v_x2_1205_, lean_object* v_x3_1206_){
_start:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; 
v___x_1207_ = l_Std_Internal_Sat_AIG_toGraphviz_toGraphvizString___redArg(v_inst_1202_, v_decls_1203_, v_x2_1205_);
v___x_1208_ = lean_string_append(v_x1_1204_, v___x_1207_);
lean_dec_ref(v___x_1207_);
return v___x_1208_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__0___boxed(lean_object* v_inst_1209_, lean_object* v_decls_1210_, lean_object* v_x1_1211_, lean_object* v_x2_1212_, lean_object* v_x3_1213_){
_start:
{
lean_object* v_res_1214_; 
v_res_1214_ = l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__0(v_inst_1209_, v_decls_1210_, v_x1_1211_, v_x2_1212_, v_x3_1213_);
lean_dec(v_x2_1212_);
lean_dec_ref(v_decls_1210_);
return v_res_1214_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__1(lean_object* v___x_1215_, lean_object* v___f_1216_, lean_object* v_acc_1217_, lean_object* v_l_1218_){
_start:
{
lean_object* v___x_1219_; 
v___x_1219_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_1215_, v___f_1216_, v_acc_1217_, v_l_1218_);
return v___x_1219_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__1(void){
_start:
{
lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; 
v___x_1221_ = lean_box(0);
v___x_1222_ = lean_unsigned_to_nat(16u);
v___x_1223_ = lean_mk_array(v___x_1222_, v___x_1221_);
return v___x_1223_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__2(void){
_start:
{
lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; 
v___x_1224_ = lean_obj_once(&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__1, &l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__1_once, _init_l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__1);
v___x_1225_ = lean_unsigned_to_nat(0u);
v___x_1226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1226_, 0, v___x_1225_);
lean_ctor_set(v___x_1226_, 1, v___x_1224_);
return v___x_1226_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___redArg(lean_object* v_inst_1248_, lean_object* v_entry_1249_){
_start:
{
lean_object* v_aig_1250_; lean_object* v_ref_1251_; lean_object* v_decls_1252_; lean_object* v_gate_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v_fst_1258_; lean_object* v_snd_1259_; lean_object* v___y_1261_; lean_object* v___x_1267_; lean_object* v_buckets_1268_; lean_object* v___x_1269_; uint8_t v___x_1270_; 
v_aig_1250_ = lean_ctor_get(v_entry_1249_, 0);
lean_inc_ref(v_aig_1250_);
v_ref_1251_ = lean_ctor_get(v_entry_1249_, 1);
lean_inc_ref(v_ref_1251_);
lean_dec_ref(v_entry_1249_);
v_decls_1252_ = lean_ctor_get(v_aig_1250_, 0);
lean_inc_ref(v_decls_1252_);
lean_dec_ref(v_aig_1250_);
v_gate_1253_ = lean_ctor_get(v_ref_1251_, 0);
lean_inc(v_gate_1253_);
lean_dec_ref(v_ref_1251_);
v___x_1254_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__0));
v___x_1255_ = lean_unsigned_to_nat(0u);
v___x_1256_ = lean_obj_once(&l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__2, &l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__2_once, _init_l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__2);
v___x_1257_ = l_Std_Internal_Sat_AIG_toGraphviz_go___redArg(v___x_1254_, v_decls_1252_, v_gate_1253_, v___x_1256_);
v_fst_1258_ = lean_ctor_get(v___x_1257_, 0);
lean_inc(v_fst_1258_);
v_snd_1259_ = lean_ctor_get(v___x_1257_, 1);
lean_inc(v_snd_1259_);
lean_dec_ref(v___x_1257_);
v___x_1267_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__14));
v_buckets_1268_ = lean_ctor_get(v_snd_1259_, 1);
lean_inc_ref(v_buckets_1268_);
lean_dec(v_snd_1259_);
v___x_1269_ = lean_array_get_size(v_buckets_1268_);
v___x_1270_ = lean_nat_dec_lt(v___x_1255_, v___x_1269_);
if (v___x_1270_ == 0)
{
lean_dec_ref(v_buckets_1268_);
lean_dec_ref(v_decls_1252_);
lean_dec_ref(v_inst_1248_);
v___y_1261_ = v___x_1254_;
goto v___jp_1260_;
}
else
{
lean_object* v___f_1271_; lean_object* v___f_1272_; size_t v___x_1273_; size_t v___x_1274_; lean_object* v___x_1275_; 
v___f_1271_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_1271_, 0, v_inst_1248_);
lean_closure_set(v___f_1271_, 1, v_decls_1252_);
v___f_1272_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_toGraphviz___redArg___lam__1), 4, 2);
lean_closure_set(v___f_1272_, 0, v___x_1267_);
lean_closure_set(v___f_1272_, 1, v___f_1271_);
v___x_1273_ = ((size_t)0ULL);
v___x_1274_ = lean_usize_of_nat(v___x_1269_);
v___x_1275_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1267_, v___f_1272_, v_buckets_1268_, v___x_1273_, v___x_1274_, v___x_1254_);
v___y_1261_ = v___x_1275_;
goto v___jp_1260_;
}
v___jp_1260_:
{
lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; 
v___x_1262_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__3));
v___x_1263_ = lean_string_append(v___x_1262_, v___y_1261_);
lean_dec_ref(v___y_1261_);
v___x_1264_ = lean_string_append(v___x_1263_, v_fst_1258_);
lean_dec(v_fst_1258_);
v___x_1265_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__4));
v___x_1266_ = lean_string_append(v___x_1264_, v___x_1265_);
return v___x_1266_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz(lean_object* v_00_u03b1_1276_, lean_object* v_inst_1277_, lean_object* v_inst_1278_, lean_object* v_inst_1279_, lean_object* v_entry_1280_){
_start:
{
lean_object* v___x_1281_; 
v___x_1281_ = l_Std_Internal_Sat_AIG_toGraphviz___redArg(v_inst_1278_, v_entry_1280_);
return v___x_1281_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toGraphviz___boxed(lean_object* v_00_u03b1_1282_, lean_object* v_inst_1283_, lean_object* v_inst_1284_, lean_object* v_inst_1285_, lean_object* v_entry_1286_){
_start:
{
lean_object* v_res_1287_; 
v_res_1287_ = l_Std_Internal_Sat_AIG_toGraphviz(v_00_u03b1_1282_, v_inst_1283_, v_inst_1284_, v_inst_1285_, v_entry_1286_);
lean_dec_ref(v_inst_1285_);
lean_dec_ref(v_inst_1283_);
return v_res_1287_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_denote_go___redArg(lean_object* v_x_1288_, lean_object* v_decls_1289_, lean_object* v_assign_1290_){
_start:
{
lean_object* v___x_1291_; 
v___x_1291_ = lean_array_fget_borrowed(v_decls_1289_, v_x_1288_);
switch(lean_obj_tag(v___x_1291_))
{
case 0:
{
uint8_t v___x_1292_; 
lean_dec_ref(v_assign_1290_);
v___x_1292_ = 0;
return v___x_1292_;
}
case 1:
{
lean_object* v_idx_1293_; lean_object* v___x_1294_; uint8_t v___x_1295_; 
v_idx_1293_ = lean_ctor_get(v___x_1291_, 0);
lean_inc(v_idx_1293_);
v___x_1294_ = lean_apply_1(v_assign_1290_, v_idx_1293_);
v___x_1295_ = lean_unbox(v___x_1294_);
return v___x_1295_;
}
default: 
{
lean_object* v_l_1296_; lean_object* v_r_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; uint8_t v_lval_1300_; lean_object* v___x_1301_; uint8_t v_rval_1302_; uint8_t v___y_1304_; lean_object* v___x_1309_; lean_object* v___x_1310_; uint8_t v___x_1311_; 
v_l_1296_ = lean_ctor_get(v___x_1291_, 0);
v_r_1297_ = lean_ctor_get(v___x_1291_, 1);
v___x_1298_ = lean_unsigned_to_nat(1u);
v___x_1299_ = lean_nat_shiftr(v_l_1296_, v___x_1298_);
lean_inc_ref(v_assign_1290_);
v_lval_1300_ = l_Std_Internal_Sat_AIG_denote_go___redArg(v___x_1299_, v_decls_1289_, v_assign_1290_);
lean_dec(v___x_1299_);
v___x_1301_ = lean_nat_shiftr(v_r_1297_, v___x_1298_);
v_rval_1302_ = l_Std_Internal_Sat_AIG_denote_go___redArg(v___x_1301_, v_decls_1289_, v_assign_1290_);
lean_dec(v___x_1301_);
v___x_1309_ = lean_nat_land(v___x_1298_, v_l_1296_);
v___x_1310_ = lean_unsigned_to_nat(0u);
v___x_1311_ = lean_nat_dec_eq(v___x_1309_, v___x_1310_);
lean_dec(v___x_1309_);
if (v___x_1311_ == 0)
{
if (v_lval_1300_ == 0)
{
v___y_1304_ = v_lval_1300_;
goto v___jp_1303_;
}
else
{
return v___x_1311_;
}
}
else
{
if (v_lval_1300_ == 0)
{
return v_lval_1300_;
}
else
{
uint8_t v___x_1312_; 
v___x_1312_ = 0;
v___y_1304_ = v___x_1312_;
goto v___jp_1303_;
}
}
v___jp_1303_:
{
lean_object* v___x_1305_; lean_object* v___x_1306_; uint8_t v___x_1307_; 
v___x_1305_ = lean_nat_land(v___x_1298_, v_r_1297_);
v___x_1306_ = lean_unsigned_to_nat(0u);
v___x_1307_ = lean_nat_dec_eq(v___x_1305_, v___x_1306_);
lean_dec(v___x_1305_);
if (v___x_1307_ == 0)
{
if (v_rval_1302_ == 0)
{
uint8_t v___x_1308_; 
v___x_1308_ = 1;
return v___x_1308_;
}
else
{
return v___y_1304_;
}
}
else
{
if (v_rval_1302_ == 0)
{
return v___y_1304_;
}
else
{
return v_rval_1302_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_denote_go___redArg___boxed(lean_object* v_x_1313_, lean_object* v_decls_1314_, lean_object* v_assign_1315_){
_start:
{
uint8_t v_res_1316_; lean_object* v_r_1317_; 
v_res_1316_ = l_Std_Internal_Sat_AIG_denote_go___redArg(v_x_1313_, v_decls_1314_, v_assign_1315_);
lean_dec_ref(v_decls_1314_);
lean_dec(v_x_1313_);
v_r_1317_ = lean_box(v_res_1316_);
return v_r_1317_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_denote_go(lean_object* v_00_u03b1_1318_, lean_object* v_x_1319_, lean_object* v_decls_1320_, lean_object* v_assign_1321_, lean_object* v_h1_1322_, lean_object* v_h2_1323_){
_start:
{
uint8_t v___x_1324_; 
v___x_1324_ = l_Std_Internal_Sat_AIG_denote_go___redArg(v_x_1319_, v_decls_1320_, v_assign_1321_);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_denote_go___boxed(lean_object* v_00_u03b1_1325_, lean_object* v_x_1326_, lean_object* v_decls_1327_, lean_object* v_assign_1328_, lean_object* v_h1_1329_, lean_object* v_h2_1330_){
_start:
{
uint8_t v_res_1331_; lean_object* v_r_1332_; 
v_res_1331_ = l_Std_Internal_Sat_AIG_denote_go(v_00_u03b1_1325_, v_x_1326_, v_decls_1327_, v_assign_1328_, v_h1_1329_, v_h2_1330_);
lean_dec_ref(v_decls_1327_);
lean_dec(v_x_1326_);
v_r_1332_ = lean_box(v_res_1331_);
return v_r_1332_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_denote___redArg(lean_object* v_assign_1333_, lean_object* v_entry_1334_){
_start:
{
lean_object* v_ref_1335_; lean_object* v_aig_1336_; lean_object* v_gate_1337_; uint8_t v_invert_1338_; lean_object* v_decls_1339_; uint8_t v___x_1340_; 
v_ref_1335_ = lean_ctor_get(v_entry_1334_, 1);
v_aig_1336_ = lean_ctor_get(v_entry_1334_, 0);
v_gate_1337_ = lean_ctor_get(v_ref_1335_, 0);
v_invert_1338_ = lean_ctor_get_uint8(v_ref_1335_, sizeof(void*)*1);
v_decls_1339_ = lean_ctor_get(v_aig_1336_, 0);
v___x_1340_ = l_Std_Internal_Sat_AIG_denote_go___redArg(v_gate_1337_, v_decls_1339_, v_assign_1333_);
if (v_invert_1338_ == 0)
{
return v___x_1340_;
}
else
{
if (v___x_1340_ == 0)
{
return v_invert_1338_;
}
else
{
uint8_t v___x_1341_; 
v___x_1341_ = 0;
return v___x_1341_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_denote___redArg___boxed(lean_object* v_assign_1342_, lean_object* v_entry_1343_){
_start:
{
uint8_t v_res_1344_; lean_object* v_r_1345_; 
v_res_1344_ = l_Std_Internal_Sat_AIG_denote___redArg(v_assign_1342_, v_entry_1343_);
lean_dec_ref(v_entry_1343_);
v_r_1345_ = lean_box(v_res_1344_);
return v_r_1345_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_denote(lean_object* v_00_u03b1_1346_, lean_object* v_inst_1347_, lean_object* v_inst_1348_, lean_object* v_assign_1349_, lean_object* v_entry_1350_){
_start:
{
uint8_t v___x_1351_; 
v___x_1351_ = l_Std_Internal_Sat_AIG_denote___redArg(v_assign_1349_, v_entry_1350_);
return v___x_1351_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_denote___boxed(lean_object* v_00_u03b1_1352_, lean_object* v_inst_1353_, lean_object* v_inst_1354_, lean_object* v_assign_1355_, lean_object* v_entry_1356_){
_start:
{
uint8_t v_res_1357_; lean_object* v_r_1358_; 
v_res_1357_ = l_Std_Internal_Sat_AIG_denote(v_00_u03b1_1352_, v_inst_1353_, v_inst_1354_, v_assign_1355_, v_entry_1356_);
lean_dec_ref(v_entry_1356_);
lean_dec_ref(v_inst_1354_);
lean_dec_ref(v_inst_1353_);
v_r_1358_ = lean_box(v_res_1357_);
return v_r_1358_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4(void){
_start:
{
lean_object* v___x_1441_; lean_object* v___x_1442_; 
v___x_1441_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__3));
v___x_1442_ = l_String_toRawSubstring_x27(v___x_1441_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1(lean_object* v_x_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_){
_start:
{
lean_object* v___x_1465_; uint8_t v___x_1466_; 
v___x_1465_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
lean_inc(v_x_1462_);
v___x_1466_ = l_Lean_Syntax_isOfKind(v_x_1462_, v___x_1465_);
if (v___x_1466_ == 0)
{
lean_object* v___x_1467_; lean_object* v___x_1468_; 
lean_dec(v_x_1462_);
v___x_1467_ = lean_box(1);
v___x_1468_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1467_);
lean_ctor_set(v___x_1468_, 1, v_a_1464_);
return v___x_1468_;
}
else
{
lean_object* v_quotContext_1469_; lean_object* v_currMacroScope_1470_; lean_object* v_ref_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; uint8_t v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; 
v_quotContext_1469_ = lean_ctor_get(v_a_1463_, 1);
v_currMacroScope_1470_ = lean_ctor_get(v_a_1463_, 2);
v_ref_1471_ = lean_ctor_get(v_a_1463_, 5);
v___x_1472_ = lean_unsigned_to_nat(1u);
v___x_1473_ = l_Lean_Syntax_getArg(v_x_1462_, v___x_1472_);
v___x_1474_ = lean_unsigned_to_nat(3u);
v___x_1475_ = l_Lean_Syntax_getArg(v_x_1462_, v___x_1474_);
lean_dec(v_x_1462_);
v___x_1476_ = 0;
v___x_1477_ = l_Lean_SourceInfo_fromRef(v_ref_1471_, v___x_1476_);
v___x_1478_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2));
v___x_1479_ = lean_obj_once(&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4, &l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4_once, _init_l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4);
v___x_1480_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__5));
lean_inc(v_currMacroScope_1470_);
lean_inc(v_quotContext_1469_);
v___x_1481_ = l_Lean_addMacroScope(v_quotContext_1469_, v___x_1480_, v_currMacroScope_1470_);
v___x_1482_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__10));
lean_inc_n(v___x_1477_, 2);
v___x_1483_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1477_);
lean_ctor_set(v___x_1483_, 1, v___x_1479_);
lean_ctor_set(v___x_1483_, 2, v___x_1481_);
lean_ctor_set(v___x_1483_, 3, v___x_1482_);
v___x_1484_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__9));
v___x_1485_ = l_Lean_Syntax_node2(v___x_1477_, v___x_1484_, v___x_1475_, v___x_1473_);
v___x_1486_ = l_Lean_Syntax_node2(v___x_1477_, v___x_1478_, v___x_1483_, v___x_1485_);
v___x_1487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1487_, 0, v___x_1486_);
lean_ctor_set(v___x_1487_, 1, v_a_1464_);
return v___x_1487_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___boxed(lean_object* v_x_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_){
_start:
{
lean_object* v_res_1491_; 
v_res_1491_ = l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1(v_x_1488_, v_a_1489_, v_a_1490_);
lean_dec_ref(v_a_1489_);
return v_res_1491_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__7(void){
_start:
{
lean_object* v___x_1508_; lean_object* v___x_1509_; 
v___x_1508_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toGraphviz___redArg___closed__0));
v___x_1509_ = l_String_toRawSubstring_x27(v___x_1508_);
return v___x_1509_;
}
}
static lean_object* _init_l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__12(void){
_start:
{
lean_object* v___x_1521_; lean_object* v___x_1522_; 
v___x_1521_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__11));
v___x_1522_ = l_String_toRawSubstring_x27(v___x_1521_);
return v___x_1522_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1(lean_object* v_x_1547_, lean_object* v_a_1548_, lean_object* v_a_1549_){
_start:
{
lean_object* v___x_1550_; uint8_t v___x_1551_; 
v___x_1550_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1));
lean_inc(v_x_1547_);
v___x_1551_ = l_Lean_Syntax_isOfKind(v_x_1547_, v___x_1550_);
if (v___x_1551_ == 0)
{
lean_object* v___x_1552_; lean_object* v___x_1553_; 
lean_dec(v_x_1547_);
v___x_1552_ = lean_box(1);
v___x_1553_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1553_, 0, v___x_1552_);
lean_ctor_set(v___x_1553_, 1, v_a_1549_);
return v___x_1553_;
}
else
{
lean_object* v_quotContext_1554_; lean_object* v_currMacroScope_1555_; lean_object* v_ref_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; uint8_t v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; 
v_quotContext_1554_ = lean_ctor_get(v_a_1548_, 1);
v_currMacroScope_1555_ = lean_ctor_get(v_a_1548_, 2);
v_ref_1556_ = lean_ctor_get(v_a_1548_, 5);
v___x_1557_ = lean_unsigned_to_nat(1u);
v___x_1558_ = l_Lean_Syntax_getArg(v_x_1547_, v___x_1557_);
v___x_1559_ = lean_unsigned_to_nat(3u);
v___x_1560_ = l_Lean_Syntax_getArg(v_x_1547_, v___x_1559_);
v___x_1561_ = lean_unsigned_to_nat(5u);
v___x_1562_ = l_Lean_Syntax_getArg(v_x_1547_, v___x_1561_);
lean_dec(v_x_1547_);
v___x_1563_ = 0;
v___x_1564_ = l_Lean_SourceInfo_fromRef(v_ref_1556_, v___x_1563_);
v___x_1565_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2));
v___x_1566_ = lean_obj_once(&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4, &l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4_once, _init_l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__4);
v___x_1567_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__5));
lean_inc_n(v_currMacroScope_1555_, 3);
lean_inc_n(v_quotContext_1554_, 3);
v___x_1568_ = l_Lean_addMacroScope(v_quotContext_1554_, v___x_1567_, v_currMacroScope_1555_);
v___x_1569_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__10));
lean_inc_n(v___x_1564_, 11);
v___x_1570_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1570_, 0, v___x_1564_);
lean_ctor_set(v___x_1570_, 1, v___x_1566_);
lean_ctor_set(v___x_1570_, 2, v___x_1568_);
lean_ctor_set(v___x_1570_, 3, v___x_1569_);
v___x_1571_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__9));
v___x_1572_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__1));
v___x_1573_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__3));
v___x_1574_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__4));
v___x_1575_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1575_, 0, v___x_1564_);
lean_ctor_set(v___x_1575_, 1, v___x_1574_);
v___x_1576_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__6));
v___x_1577_ = lean_obj_once(&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__7, &l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__7_once, _init_l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__7);
v___x_1578_ = lean_box(0);
v___x_1579_ = l_Lean_addMacroScope(v_quotContext_1554_, v___x_1578_, v_currMacroScope_1555_);
v___x_1580_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__10));
v___x_1581_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1581_, 0, v___x_1564_);
lean_ctor_set(v___x_1581_, 1, v___x_1577_);
lean_ctor_set(v___x_1581_, 2, v___x_1579_);
lean_ctor_set(v___x_1581_, 3, v___x_1580_);
v___x_1582_ = l_Lean_Syntax_node1(v___x_1564_, v___x_1576_, v___x_1581_);
v___x_1583_ = l_Lean_Syntax_node2(v___x_1564_, v___x_1573_, v___x_1575_, v___x_1582_);
v___x_1584_ = lean_obj_once(&l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__12, &l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__12_once, _init_l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__12);
v___x_1585_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__15));
v___x_1586_ = l_Lean_addMacroScope(v_quotContext_1554_, v___x_1585_, v_currMacroScope_1555_);
v___x_1587_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__20));
v___x_1588_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_1588_, 0, v___x_1564_);
lean_ctor_set(v___x_1588_, 1, v___x_1584_);
lean_ctor_set(v___x_1588_, 2, v___x_1586_);
lean_ctor_set(v___x_1588_, 3, v___x_1587_);
v___x_1589_ = l_Lean_Syntax_node2(v___x_1564_, v___x_1571_, v___x_1558_, v___x_1560_);
v___x_1590_ = l_Lean_Syntax_node2(v___x_1564_, v___x_1565_, v___x_1588_, v___x_1589_);
v___x_1591_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___closed__21));
v___x_1592_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1592_, 0, v___x_1564_);
lean_ctor_set(v___x_1592_, 1, v___x_1591_);
v___x_1593_ = l_Lean_Syntax_node3(v___x_1564_, v___x_1572_, v___x_1583_, v___x_1590_, v___x_1592_);
v___x_1594_ = l_Lean_Syntax_node2(v___x_1564_, v___x_1571_, v___x_1562_, v___x_1593_);
v___x_1595_ = l_Lean_Syntax_node2(v___x_1564_, v___x_1565_, v___x_1570_, v___x_1594_);
v___x_1596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1596_, 0, v___x_1595_);
lean_ctor_set(v___x_1596_, 1, v_a_1549_);
return v___x_1596_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1___boxed(lean_object* v_x_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_){
_start:
{
lean_object* v_res_1600_; 
v_res_1600_ = l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___x2c___u27e7__1(v_x_1597_, v_a_1598_, v_a_1599_);
lean_dec_ref(v_a_1598_);
return v_res_1600_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_unexpandDenote(lean_object* v_x_1655_, lean_object* v_a_1656_, lean_object* v_a_1657_){
_start:
{
lean_object* v___x_1658_; uint8_t v___x_1659_; 
v___x_1658_ = ((lean_object*)(l_Std_Internal_Sat_AIG___aux__Std__Internal__Sat__AIG__Basic______macroRules__Std__Internal__Sat__AIG__term_u27e6___x2c___u27e7__1___closed__2));
lean_inc(v_x_1655_);
v___x_1659_ = l_Lean_Syntax_isOfKind(v_x_1655_, v___x_1658_);
if (v___x_1659_ == 0)
{
lean_object* v___x_1660_; lean_object* v___x_1661_; 
lean_dec(v_x_1655_);
v___x_1660_ = lean_box(0);
v___x_1661_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1661_, 0, v___x_1660_);
lean_ctor_set(v___x_1661_, 1, v_a_1657_);
return v___x_1661_;
}
else
{
lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; uint8_t v___x_1665_; 
v___x_1662_ = lean_unsigned_to_nat(1u);
v___x_1663_ = l_Lean_Syntax_getArg(v_x_1655_, v___x_1662_);
lean_dec(v_x_1655_);
v___x_1664_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_1663_);
v___x_1665_ = l_Lean_Syntax_matchesNull(v___x_1663_, v___x_1664_);
if (v___x_1665_ == 0)
{
lean_object* v___x_1666_; lean_object* v___x_1667_; 
lean_dec(v___x_1663_);
v___x_1666_ = lean_box(0);
v___x_1667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1666_);
lean_ctor_set(v___x_1667_, 1, v_a_1657_);
return v___x_1667_;
}
else
{
lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; uint8_t v___x_1671_; 
v___x_1668_ = lean_unsigned_to_nat(0u);
v___x_1669_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1668_);
v___x_1670_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__1));
lean_inc(v___x_1669_);
v___x_1671_ = l_Lean_Syntax_isOfKind(v___x_1669_, v___x_1670_);
if (v___x_1671_ == 0)
{
lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1672_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1673_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1671_);
v___x_1674_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1675_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1673_, 3);
v___x_1676_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1676_, 0, v___x_1673_);
lean_ctor_set(v___x_1676_, 1, v___x_1675_);
v___x_1677_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1678_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1678_, 0, v___x_1673_);
lean_ctor_set(v___x_1678_, 1, v___x_1677_);
v___x_1679_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1680_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1680_, 0, v___x_1673_);
lean_ctor_set(v___x_1680_, 1, v___x_1679_);
v___x_1681_ = l_Lean_Syntax_node5(v___x_1673_, v___x_1674_, v___x_1676_, v___x_1669_, v___x_1678_, v___x_1672_, v___x_1680_);
v___x_1682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1682_, 0, v___x_1681_);
lean_ctor_set(v___x_1682_, 1, v_a_1657_);
return v___x_1682_;
}
else
{
lean_object* v___x_1683_; uint8_t v___x_1684_; 
v___x_1683_ = l_Lean_Syntax_getArg(v___x_1669_, v___x_1662_);
v___x_1684_ = l_Lean_Syntax_matchesNull(v___x_1683_, v___x_1668_);
if (v___x_1684_ == 0)
{
lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; 
v___x_1685_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1686_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1684_);
v___x_1687_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1688_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1686_, 3);
v___x_1689_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1689_, 0, v___x_1686_);
lean_ctor_set(v___x_1689_, 1, v___x_1688_);
v___x_1690_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1691_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1691_, 0, v___x_1686_);
lean_ctor_set(v___x_1691_, 1, v___x_1690_);
v___x_1692_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1693_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1693_, 0, v___x_1686_);
lean_ctor_set(v___x_1693_, 1, v___x_1692_);
v___x_1694_ = l_Lean_Syntax_node5(v___x_1686_, v___x_1687_, v___x_1689_, v___x_1669_, v___x_1691_, v___x_1685_, v___x_1693_);
v___x_1695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1695_, 0, v___x_1694_);
lean_ctor_set(v___x_1695_, 1, v_a_1657_);
return v___x_1695_;
}
else
{
lean_object* v___x_1696_; lean_object* v___x_1697_; uint8_t v___x_1698_; 
v___x_1696_ = l_Lean_Syntax_getArg(v___x_1669_, v___x_1664_);
v___x_1697_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__4));
lean_inc(v___x_1696_);
v___x_1698_ = l_Lean_Syntax_isOfKind(v___x_1696_, v___x_1697_);
if (v___x_1698_ == 0)
{
lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; 
lean_dec(v___x_1696_);
v___x_1699_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1700_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1698_);
v___x_1701_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1702_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1700_, 3);
v___x_1703_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1703_, 0, v___x_1700_);
lean_ctor_set(v___x_1703_, 1, v___x_1702_);
v___x_1704_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1705_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1705_, 0, v___x_1700_);
lean_ctor_set(v___x_1705_, 1, v___x_1704_);
v___x_1706_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1707_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1707_, 0, v___x_1700_);
lean_ctor_set(v___x_1707_, 1, v___x_1706_);
v___x_1708_ = l_Lean_Syntax_node5(v___x_1700_, v___x_1701_, v___x_1703_, v___x_1669_, v___x_1705_, v___x_1699_, v___x_1707_);
v___x_1709_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1709_, 0, v___x_1708_);
lean_ctor_set(v___x_1709_, 1, v_a_1657_);
return v___x_1709_;
}
else
{
lean_object* v___x_1710_; lean_object* v___x_1711_; uint8_t v___x_1712_; 
v___x_1710_ = l_Lean_Syntax_getArg(v___x_1696_, v___x_1668_);
lean_dec(v___x_1696_);
v___x_1711_ = lean_unsigned_to_nat(5u);
lean_inc(v___x_1710_);
v___x_1712_ = l_Lean_Syntax_matchesNull(v___x_1710_, v___x_1711_);
if (v___x_1712_ == 0)
{
lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; 
lean_dec(v___x_1710_);
v___x_1713_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1714_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1712_);
v___x_1715_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1716_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1714_, 3);
v___x_1717_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1717_, 0, v___x_1714_);
lean_ctor_set(v___x_1717_, 1, v___x_1716_);
v___x_1718_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1719_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1719_, 0, v___x_1714_);
lean_ctor_set(v___x_1719_, 1, v___x_1718_);
v___x_1720_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1721_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1721_, 0, v___x_1714_);
lean_ctor_set(v___x_1721_, 1, v___x_1720_);
v___x_1722_ = l_Lean_Syntax_node5(v___x_1714_, v___x_1715_, v___x_1717_, v___x_1669_, v___x_1719_, v___x_1713_, v___x_1721_);
v___x_1723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1723_, 0, v___x_1722_);
lean_ctor_set(v___x_1723_, 1, v_a_1657_);
return v___x_1723_;
}
else
{
lean_object* v___x_1724_; lean_object* v___x_1725_; uint8_t v___x_1726_; 
v___x_1724_ = l_Lean_Syntax_getArg(v___x_1710_, v___x_1668_);
v___x_1725_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__6));
lean_inc(v___x_1724_);
v___x_1726_ = l_Lean_Syntax_isOfKind(v___x_1724_, v___x_1725_);
if (v___x_1726_ == 0)
{
lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
lean_dec(v___x_1724_);
lean_dec(v___x_1710_);
v___x_1727_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1728_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1726_);
v___x_1729_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1730_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1728_, 3);
v___x_1731_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1731_, 0, v___x_1728_);
lean_ctor_set(v___x_1731_, 1, v___x_1730_);
v___x_1732_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1733_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1733_, 0, v___x_1728_);
lean_ctor_set(v___x_1733_, 1, v___x_1732_);
v___x_1734_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1735_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1735_, 0, v___x_1728_);
lean_ctor_set(v___x_1735_, 1, v___x_1734_);
v___x_1736_ = l_Lean_Syntax_node5(v___x_1728_, v___x_1729_, v___x_1731_, v___x_1669_, v___x_1733_, v___x_1727_, v___x_1735_);
v___x_1737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1737_, 0, v___x_1736_);
lean_ctor_set(v___x_1737_, 1, v_a_1657_);
return v___x_1737_;
}
else
{
lean_object* v___x_1738_; lean_object* v___x_1739_; uint8_t v___x_1740_; 
v___x_1738_ = l_Lean_Syntax_getArg(v___x_1724_, v___x_1668_);
v___x_1739_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__8));
lean_inc(v___x_1738_);
v___x_1740_ = l_Lean_Syntax_isOfKind(v___x_1738_, v___x_1739_);
if (v___x_1740_ == 0)
{
lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; 
lean_dec(v___x_1738_);
lean_dec(v___x_1724_);
lean_dec(v___x_1710_);
v___x_1741_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1742_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1740_);
v___x_1743_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1744_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1742_, 3);
v___x_1745_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1745_, 0, v___x_1742_);
lean_ctor_set(v___x_1745_, 1, v___x_1744_);
v___x_1746_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1747_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1747_, 0, v___x_1742_);
lean_ctor_set(v___x_1747_, 1, v___x_1746_);
v___x_1748_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1749_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1749_, 0, v___x_1742_);
lean_ctor_set(v___x_1749_, 1, v___x_1748_);
v___x_1750_ = l_Lean_Syntax_node5(v___x_1742_, v___x_1743_, v___x_1745_, v___x_1669_, v___x_1747_, v___x_1741_, v___x_1749_);
v___x_1751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1751_, 0, v___x_1750_);
lean_ctor_set(v___x_1751_, 1, v_a_1657_);
return v___x_1751_;
}
else
{
lean_object* v___x_1752_; lean_object* v___x_1753_; uint8_t v___x_1754_; 
v___x_1752_ = l_Lean_Syntax_getArg(v___x_1738_, v___x_1668_);
v___x_1753_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__10));
v___x_1754_ = l_Lean_Syntax_matchesIdent(v___x_1752_, v___x_1753_);
lean_dec(v___x_1752_);
if (v___x_1754_ == 0)
{
lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; 
lean_dec(v___x_1738_);
lean_dec(v___x_1724_);
lean_dec(v___x_1710_);
v___x_1755_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1756_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1754_);
v___x_1757_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1758_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1756_, 3);
v___x_1759_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1759_, 0, v___x_1756_);
lean_ctor_set(v___x_1759_, 1, v___x_1758_);
v___x_1760_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1761_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1761_, 0, v___x_1756_);
lean_ctor_set(v___x_1761_, 1, v___x_1760_);
v___x_1762_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1763_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1763_, 0, v___x_1756_);
lean_ctor_set(v___x_1763_, 1, v___x_1762_);
v___x_1764_ = l_Lean_Syntax_node5(v___x_1756_, v___x_1757_, v___x_1759_, v___x_1669_, v___x_1761_, v___x_1755_, v___x_1763_);
v___x_1765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1765_, 0, v___x_1764_);
lean_ctor_set(v___x_1765_, 1, v_a_1657_);
return v___x_1765_;
}
else
{
lean_object* v___x_1766_; uint8_t v___x_1767_; 
v___x_1766_ = l_Lean_Syntax_getArg(v___x_1738_, v___x_1662_);
lean_dec(v___x_1738_);
v___x_1767_ = l_Lean_Syntax_matchesNull(v___x_1766_, v___x_1668_);
if (v___x_1767_ == 0)
{
lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; 
lean_dec(v___x_1724_);
lean_dec(v___x_1710_);
v___x_1768_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1769_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1767_);
v___x_1770_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1771_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1769_, 3);
v___x_1772_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1772_, 0, v___x_1769_);
lean_ctor_set(v___x_1772_, 1, v___x_1771_);
v___x_1773_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1774_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1774_, 0, v___x_1769_);
lean_ctor_set(v___x_1774_, 1, v___x_1773_);
v___x_1775_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1776_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1776_, 0, v___x_1769_);
lean_ctor_set(v___x_1776_, 1, v___x_1775_);
v___x_1777_ = l_Lean_Syntax_node5(v___x_1769_, v___x_1770_, v___x_1772_, v___x_1669_, v___x_1774_, v___x_1768_, v___x_1776_);
v___x_1778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1778_, 0, v___x_1777_);
lean_ctor_set(v___x_1778_, 1, v_a_1657_);
return v___x_1778_;
}
else
{
lean_object* v___x_1779_; lean_object* v___x_1780_; uint8_t v___x_1781_; 
v___x_1779_ = l_Lean_Syntax_getArg(v___x_1724_, v___x_1662_);
lean_dec(v___x_1724_);
v___x_1780_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_1779_);
v___x_1781_ = l_Lean_Syntax_matchesNull(v___x_1779_, v___x_1780_);
if (v___x_1781_ == 0)
{
lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; 
lean_dec(v___x_1779_);
lean_dec(v___x_1710_);
v___x_1782_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1783_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1781_);
v___x_1784_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1785_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1783_, 3);
v___x_1786_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1786_, 0, v___x_1783_);
lean_ctor_set(v___x_1786_, 1, v___x_1785_);
v___x_1787_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1788_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1788_, 0, v___x_1783_);
lean_ctor_set(v___x_1788_, 1, v___x_1787_);
v___x_1789_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1790_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1790_, 0, v___x_1783_);
lean_ctor_set(v___x_1790_, 1, v___x_1789_);
v___x_1791_ = l_Lean_Syntax_node5(v___x_1783_, v___x_1784_, v___x_1786_, v___x_1669_, v___x_1788_, v___x_1782_, v___x_1790_);
v___x_1792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1792_, 0, v___x_1791_);
lean_ctor_set(v___x_1792_, 1, v_a_1657_);
return v___x_1792_;
}
else
{
lean_object* v___x_1793_; uint8_t v___x_1794_; 
v___x_1793_ = l_Lean_Syntax_getArg(v___x_1779_, v___x_1668_);
v___x_1794_ = l_Lean_Syntax_matchesNull(v___x_1793_, v___x_1668_);
if (v___x_1794_ == 0)
{
lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; 
lean_dec(v___x_1779_);
lean_dec(v___x_1710_);
v___x_1795_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1796_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1794_);
v___x_1797_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1798_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1796_, 3);
v___x_1799_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1799_, 0, v___x_1796_);
lean_ctor_set(v___x_1799_, 1, v___x_1798_);
v___x_1800_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1801_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1801_, 0, v___x_1796_);
lean_ctor_set(v___x_1801_, 1, v___x_1800_);
v___x_1802_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1803_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1803_, 0, v___x_1796_);
lean_ctor_set(v___x_1803_, 1, v___x_1802_);
v___x_1804_ = l_Lean_Syntax_node5(v___x_1796_, v___x_1797_, v___x_1799_, v___x_1669_, v___x_1801_, v___x_1795_, v___x_1803_);
v___x_1805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1805_, 0, v___x_1804_);
lean_ctor_set(v___x_1805_, 1, v_a_1657_);
return v___x_1805_;
}
else
{
lean_object* v___x_1806_; uint8_t v___x_1807_; 
v___x_1806_ = l_Lean_Syntax_getArg(v___x_1779_, v___x_1662_);
v___x_1807_ = l_Lean_Syntax_matchesNull(v___x_1806_, v___x_1668_);
if (v___x_1807_ == 0)
{
lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; 
lean_dec(v___x_1779_);
lean_dec(v___x_1710_);
v___x_1808_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1809_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1807_);
v___x_1810_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1811_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1809_, 3);
v___x_1812_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1812_, 0, v___x_1809_);
lean_ctor_set(v___x_1812_, 1, v___x_1811_);
v___x_1813_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1814_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1814_, 0, v___x_1809_);
lean_ctor_set(v___x_1814_, 1, v___x_1813_);
v___x_1815_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1816_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1816_, 0, v___x_1809_);
lean_ctor_set(v___x_1816_, 1, v___x_1815_);
v___x_1817_ = l_Lean_Syntax_node5(v___x_1809_, v___x_1810_, v___x_1812_, v___x_1669_, v___x_1814_, v___x_1808_, v___x_1816_);
v___x_1818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1818_, 0, v___x_1817_);
lean_ctor_set(v___x_1818_, 1, v_a_1657_);
return v___x_1818_;
}
else
{
lean_object* v___x_1819_; lean_object* v___x_1820_; uint8_t v___x_1821_; 
v___x_1819_ = l_Lean_Syntax_getArg(v___x_1779_, v___x_1664_);
lean_dec(v___x_1779_);
v___x_1820_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__12));
lean_inc(v___x_1819_);
v___x_1821_ = l_Lean_Syntax_isOfKind(v___x_1819_, v___x_1820_);
if (v___x_1821_ == 0)
{
lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; 
lean_dec(v___x_1819_);
lean_dec(v___x_1710_);
v___x_1822_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1823_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1821_);
v___x_1824_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1825_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1823_, 3);
v___x_1826_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1826_, 0, v___x_1823_);
lean_ctor_set(v___x_1826_, 1, v___x_1825_);
v___x_1827_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1828_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1828_, 0, v___x_1823_);
lean_ctor_set(v___x_1828_, 1, v___x_1827_);
v___x_1829_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1830_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1830_, 0, v___x_1823_);
lean_ctor_set(v___x_1830_, 1, v___x_1829_);
v___x_1831_ = l_Lean_Syntax_node5(v___x_1823_, v___x_1824_, v___x_1826_, v___x_1669_, v___x_1828_, v___x_1822_, v___x_1830_);
v___x_1832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1832_, 0, v___x_1831_);
lean_ctor_set(v___x_1832_, 1, v_a_1657_);
return v___x_1832_;
}
else
{
lean_object* v___x_1833_; uint8_t v___x_1834_; 
v___x_1833_ = l_Lean_Syntax_getArg(v___x_1819_, v___x_1662_);
v___x_1834_ = l_Lean_Syntax_matchesNull(v___x_1833_, v___x_1668_);
if (v___x_1834_ == 0)
{
lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; 
lean_dec(v___x_1819_);
lean_dec(v___x_1710_);
v___x_1835_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1836_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1834_);
v___x_1837_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1838_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1836_, 3);
v___x_1839_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1839_, 0, v___x_1836_);
lean_ctor_set(v___x_1839_, 1, v___x_1838_);
v___x_1840_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1841_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1841_, 0, v___x_1836_);
lean_ctor_set(v___x_1841_, 1, v___x_1840_);
v___x_1842_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1843_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1843_, 0, v___x_1836_);
lean_ctor_set(v___x_1843_, 1, v___x_1842_);
v___x_1844_ = l_Lean_Syntax_node5(v___x_1836_, v___x_1837_, v___x_1839_, v___x_1669_, v___x_1841_, v___x_1835_, v___x_1843_);
v___x_1845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1845_, 0, v___x_1844_);
lean_ctor_set(v___x_1845_, 1, v_a_1657_);
return v___x_1845_;
}
else
{
lean_object* v___x_1846_; uint8_t v___x_1847_; 
v___x_1846_ = l_Lean_Syntax_getArg(v___x_1710_, v___x_1664_);
lean_inc(v___x_1846_);
v___x_1847_ = l_Lean_Syntax_isOfKind(v___x_1846_, v___x_1725_);
if (v___x_1847_ == 0)
{
lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; 
lean_dec(v___x_1846_);
lean_dec(v___x_1819_);
lean_dec(v___x_1710_);
v___x_1848_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1849_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1847_);
v___x_1850_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1851_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1849_, 3);
v___x_1852_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1852_, 0, v___x_1849_);
lean_ctor_set(v___x_1852_, 1, v___x_1851_);
v___x_1853_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1854_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1854_, 0, v___x_1849_);
lean_ctor_set(v___x_1854_, 1, v___x_1853_);
v___x_1855_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1856_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1856_, 0, v___x_1849_);
lean_ctor_set(v___x_1856_, 1, v___x_1855_);
v___x_1857_ = l_Lean_Syntax_node5(v___x_1849_, v___x_1850_, v___x_1852_, v___x_1669_, v___x_1854_, v___x_1848_, v___x_1856_);
v___x_1858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1858_, 0, v___x_1857_);
lean_ctor_set(v___x_1858_, 1, v_a_1657_);
return v___x_1858_;
}
else
{
lean_object* v___x_1859_; uint8_t v___x_1860_; 
v___x_1859_ = l_Lean_Syntax_getArg(v___x_1846_, v___x_1668_);
lean_inc(v___x_1859_);
v___x_1860_ = l_Lean_Syntax_isOfKind(v___x_1859_, v___x_1739_);
if (v___x_1860_ == 0)
{
lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; 
lean_dec(v___x_1859_);
lean_dec(v___x_1846_);
lean_dec(v___x_1819_);
lean_dec(v___x_1710_);
v___x_1861_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1862_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1860_);
v___x_1863_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1864_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1862_, 3);
v___x_1865_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1865_, 0, v___x_1862_);
lean_ctor_set(v___x_1865_, 1, v___x_1864_);
v___x_1866_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1867_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1867_, 0, v___x_1862_);
lean_ctor_set(v___x_1867_, 1, v___x_1866_);
v___x_1868_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1869_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1869_, 0, v___x_1862_);
lean_ctor_set(v___x_1869_, 1, v___x_1868_);
v___x_1870_ = l_Lean_Syntax_node5(v___x_1862_, v___x_1863_, v___x_1865_, v___x_1669_, v___x_1867_, v___x_1861_, v___x_1869_);
v___x_1871_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1870_);
lean_ctor_set(v___x_1871_, 1, v_a_1657_);
return v___x_1871_;
}
else
{
lean_object* v___x_1872_; lean_object* v___x_1873_; uint8_t v___x_1874_; 
v___x_1872_ = l_Lean_Syntax_getArg(v___x_1859_, v___x_1668_);
v___x_1873_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__14));
v___x_1874_ = l_Lean_Syntax_matchesIdent(v___x_1872_, v___x_1873_);
lean_dec(v___x_1872_);
if (v___x_1874_ == 0)
{
lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; 
lean_dec(v___x_1859_);
lean_dec(v___x_1846_);
lean_dec(v___x_1819_);
lean_dec(v___x_1710_);
v___x_1875_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1876_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1874_);
v___x_1877_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1878_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1876_, 3);
v___x_1879_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1879_, 0, v___x_1876_);
lean_ctor_set(v___x_1879_, 1, v___x_1878_);
v___x_1880_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1881_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1881_, 0, v___x_1876_);
lean_ctor_set(v___x_1881_, 1, v___x_1880_);
v___x_1882_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1883_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1883_, 0, v___x_1876_);
lean_ctor_set(v___x_1883_, 1, v___x_1882_);
v___x_1884_ = l_Lean_Syntax_node5(v___x_1876_, v___x_1877_, v___x_1879_, v___x_1669_, v___x_1881_, v___x_1875_, v___x_1883_);
v___x_1885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1885_, 0, v___x_1884_);
lean_ctor_set(v___x_1885_, 1, v_a_1657_);
return v___x_1885_;
}
else
{
lean_object* v___x_1886_; uint8_t v___x_1887_; 
v___x_1886_ = l_Lean_Syntax_getArg(v___x_1859_, v___x_1662_);
lean_dec(v___x_1859_);
v___x_1887_ = l_Lean_Syntax_matchesNull(v___x_1886_, v___x_1668_);
if (v___x_1887_ == 0)
{
lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; 
lean_dec(v___x_1846_);
lean_dec(v___x_1819_);
lean_dec(v___x_1710_);
v___x_1888_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1889_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1887_);
v___x_1890_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1891_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1889_, 3);
v___x_1892_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1892_, 0, v___x_1889_);
lean_ctor_set(v___x_1892_, 1, v___x_1891_);
v___x_1893_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1894_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1894_, 0, v___x_1889_);
lean_ctor_set(v___x_1894_, 1, v___x_1893_);
v___x_1895_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1896_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1896_, 0, v___x_1889_);
lean_ctor_set(v___x_1896_, 1, v___x_1895_);
v___x_1897_ = l_Lean_Syntax_node5(v___x_1889_, v___x_1890_, v___x_1892_, v___x_1669_, v___x_1894_, v___x_1888_, v___x_1896_);
v___x_1898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1898_, 0, v___x_1897_);
lean_ctor_set(v___x_1898_, 1, v_a_1657_);
return v___x_1898_;
}
else
{
lean_object* v___x_1899_; uint8_t v___x_1900_; 
v___x_1899_ = l_Lean_Syntax_getArg(v___x_1846_, v___x_1662_);
lean_dec(v___x_1846_);
lean_inc(v___x_1899_);
v___x_1900_ = l_Lean_Syntax_matchesNull(v___x_1899_, v___x_1780_);
if (v___x_1900_ == 0)
{
lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; 
lean_dec(v___x_1899_);
lean_dec(v___x_1819_);
lean_dec(v___x_1710_);
v___x_1901_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1902_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1900_);
v___x_1903_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1904_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1902_, 3);
v___x_1905_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1905_, 0, v___x_1902_);
lean_ctor_set(v___x_1905_, 1, v___x_1904_);
v___x_1906_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1907_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1907_, 0, v___x_1902_);
lean_ctor_set(v___x_1907_, 1, v___x_1906_);
v___x_1908_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1909_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1909_, 0, v___x_1902_);
lean_ctor_set(v___x_1909_, 1, v___x_1908_);
v___x_1910_ = l_Lean_Syntax_node5(v___x_1902_, v___x_1903_, v___x_1905_, v___x_1669_, v___x_1907_, v___x_1901_, v___x_1909_);
v___x_1911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1911_, 0, v___x_1910_);
lean_ctor_set(v___x_1911_, 1, v_a_1657_);
return v___x_1911_;
}
else
{
lean_object* v___x_1912_; uint8_t v___x_1913_; 
v___x_1912_ = l_Lean_Syntax_getArg(v___x_1899_, v___x_1668_);
v___x_1913_ = l_Lean_Syntax_matchesNull(v___x_1912_, v___x_1668_);
if (v___x_1913_ == 0)
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; 
lean_dec(v___x_1899_);
lean_dec(v___x_1819_);
lean_dec(v___x_1710_);
v___x_1914_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1915_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1913_);
v___x_1916_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1917_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1915_, 3);
v___x_1918_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1918_, 0, v___x_1915_);
lean_ctor_set(v___x_1918_, 1, v___x_1917_);
v___x_1919_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1920_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1915_);
lean_ctor_set(v___x_1920_, 1, v___x_1919_);
v___x_1921_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1922_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1922_, 0, v___x_1915_);
lean_ctor_set(v___x_1922_, 1, v___x_1921_);
v___x_1923_ = l_Lean_Syntax_node5(v___x_1915_, v___x_1916_, v___x_1918_, v___x_1669_, v___x_1920_, v___x_1914_, v___x_1922_);
v___x_1924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1924_, 0, v___x_1923_);
lean_ctor_set(v___x_1924_, 1, v_a_1657_);
return v___x_1924_;
}
else
{
lean_object* v___x_1925_; uint8_t v___x_1926_; 
v___x_1925_ = l_Lean_Syntax_getArg(v___x_1899_, v___x_1662_);
v___x_1926_ = l_Lean_Syntax_matchesNull(v___x_1925_, v___x_1668_);
if (v___x_1926_ == 0)
{
lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; 
lean_dec(v___x_1899_);
lean_dec(v___x_1819_);
lean_dec(v___x_1710_);
v___x_1927_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1928_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1926_);
v___x_1929_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1930_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1928_, 3);
v___x_1931_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1928_);
lean_ctor_set(v___x_1931_, 1, v___x_1930_);
v___x_1932_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1933_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1933_, 0, v___x_1928_);
lean_ctor_set(v___x_1933_, 1, v___x_1932_);
v___x_1934_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1935_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1935_, 0, v___x_1928_);
lean_ctor_set(v___x_1935_, 1, v___x_1934_);
v___x_1936_ = l_Lean_Syntax_node5(v___x_1928_, v___x_1929_, v___x_1931_, v___x_1669_, v___x_1933_, v___x_1927_, v___x_1935_);
v___x_1937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1937_, 0, v___x_1936_);
lean_ctor_set(v___x_1937_, 1, v_a_1657_);
return v___x_1937_;
}
else
{
lean_object* v___x_1938_; uint8_t v___x_1939_; 
v___x_1938_ = l_Lean_Syntax_getArg(v___x_1899_, v___x_1664_);
lean_dec(v___x_1899_);
lean_inc(v___x_1938_);
v___x_1939_ = l_Lean_Syntax_isOfKind(v___x_1938_, v___x_1820_);
if (v___x_1939_ == 0)
{
lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; 
lean_dec(v___x_1938_);
lean_dec(v___x_1819_);
lean_dec(v___x_1710_);
v___x_1940_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1941_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1939_);
v___x_1942_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1943_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1941_, 3);
v___x_1944_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1944_, 0, v___x_1941_);
lean_ctor_set(v___x_1944_, 1, v___x_1943_);
v___x_1945_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1946_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1946_, 0, v___x_1941_);
lean_ctor_set(v___x_1946_, 1, v___x_1945_);
v___x_1947_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1948_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1948_, 0, v___x_1941_);
lean_ctor_set(v___x_1948_, 1, v___x_1947_);
v___x_1949_ = l_Lean_Syntax_node5(v___x_1941_, v___x_1942_, v___x_1944_, v___x_1669_, v___x_1946_, v___x_1940_, v___x_1948_);
v___x_1950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1950_, 0, v___x_1949_);
lean_ctor_set(v___x_1950_, 1, v_a_1657_);
return v___x_1950_;
}
else
{
lean_object* v___x_1951_; uint8_t v___x_1952_; 
v___x_1951_ = l_Lean_Syntax_getArg(v___x_1938_, v___x_1662_);
v___x_1952_ = l_Lean_Syntax_matchesNull(v___x_1951_, v___x_1668_);
if (v___x_1952_ == 0)
{
lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; 
lean_dec(v___x_1938_);
lean_dec(v___x_1819_);
lean_dec(v___x_1710_);
v___x_1953_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1954_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1952_);
v___x_1955_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1956_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1954_, 3);
v___x_1957_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1957_, 0, v___x_1954_);
lean_ctor_set(v___x_1957_, 1, v___x_1956_);
v___x_1958_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1959_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1959_, 0, v___x_1954_);
lean_ctor_set(v___x_1959_, 1, v___x_1958_);
v___x_1960_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1961_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1954_);
lean_ctor_set(v___x_1961_, 1, v___x_1960_);
v___x_1962_ = l_Lean_Syntax_node5(v___x_1954_, v___x_1955_, v___x_1957_, v___x_1669_, v___x_1959_, v___x_1953_, v___x_1961_);
v___x_1963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1963_, 0, v___x_1962_);
lean_ctor_set(v___x_1963_, 1, v_a_1657_);
return v___x_1963_;
}
else
{
lean_object* v___x_1964_; lean_object* v___x_1965_; uint8_t v___x_1966_; 
v___x_1964_ = lean_unsigned_to_nat(4u);
v___x_1965_ = l_Lean_Syntax_getArg(v___x_1710_, v___x_1964_);
lean_dec(v___x_1710_);
lean_inc(v___x_1965_);
v___x_1966_ = l_Lean_Syntax_isOfKind(v___x_1965_, v___x_1725_);
if (v___x_1966_ == 0)
{
lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; 
lean_dec(v___x_1965_);
lean_dec(v___x_1938_);
lean_dec(v___x_1819_);
v___x_1967_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1968_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1966_);
v___x_1969_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1970_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1968_, 3);
v___x_1971_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1971_, 0, v___x_1968_);
lean_ctor_set(v___x_1971_, 1, v___x_1970_);
v___x_1972_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1973_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1973_, 0, v___x_1968_);
lean_ctor_set(v___x_1973_, 1, v___x_1972_);
v___x_1974_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1975_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1975_, 0, v___x_1968_);
lean_ctor_set(v___x_1975_, 1, v___x_1974_);
v___x_1976_ = l_Lean_Syntax_node5(v___x_1968_, v___x_1969_, v___x_1971_, v___x_1669_, v___x_1973_, v___x_1967_, v___x_1975_);
v___x_1977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1977_, 0, v___x_1976_);
lean_ctor_set(v___x_1977_, 1, v_a_1657_);
return v___x_1977_;
}
else
{
lean_object* v___x_1978_; uint8_t v___x_1979_; 
v___x_1978_ = l_Lean_Syntax_getArg(v___x_1965_, v___x_1668_);
lean_inc(v___x_1978_);
v___x_1979_ = l_Lean_Syntax_isOfKind(v___x_1978_, v___x_1739_);
if (v___x_1979_ == 0)
{
lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; 
lean_dec(v___x_1978_);
lean_dec(v___x_1965_);
lean_dec(v___x_1938_);
lean_dec(v___x_1819_);
v___x_1980_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1981_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1979_);
v___x_1982_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1983_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1981_, 3);
v___x_1984_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1984_, 0, v___x_1981_);
lean_ctor_set(v___x_1984_, 1, v___x_1983_);
v___x_1985_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_1986_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1986_, 0, v___x_1981_);
lean_ctor_set(v___x_1986_, 1, v___x_1985_);
v___x_1987_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_1988_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1988_, 0, v___x_1981_);
lean_ctor_set(v___x_1988_, 1, v___x_1987_);
v___x_1989_ = l_Lean_Syntax_node5(v___x_1981_, v___x_1982_, v___x_1984_, v___x_1669_, v___x_1986_, v___x_1980_, v___x_1988_);
v___x_1990_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1990_, 0, v___x_1989_);
lean_ctor_set(v___x_1990_, 1, v_a_1657_);
return v___x_1990_;
}
else
{
lean_object* v___x_1991_; lean_object* v___x_1992_; uint8_t v___x_1993_; 
v___x_1991_ = l_Lean_Syntax_getArg(v___x_1978_, v___x_1668_);
v___x_1992_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__16));
v___x_1993_ = l_Lean_Syntax_matchesIdent(v___x_1991_, v___x_1992_);
lean_dec(v___x_1991_);
if (v___x_1993_ == 0)
{
lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; 
lean_dec(v___x_1978_);
lean_dec(v___x_1965_);
lean_dec(v___x_1938_);
lean_dec(v___x_1819_);
v___x_1994_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_1995_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_1993_);
v___x_1996_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_1997_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_1995_, 3);
v___x_1998_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1998_, 0, v___x_1995_);
lean_ctor_set(v___x_1998_, 1, v___x_1997_);
v___x_1999_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2000_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2000_, 0, v___x_1995_);
lean_ctor_set(v___x_2000_, 1, v___x_1999_);
v___x_2001_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2002_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2002_, 0, v___x_1995_);
lean_ctor_set(v___x_2002_, 1, v___x_2001_);
v___x_2003_ = l_Lean_Syntax_node5(v___x_1995_, v___x_1996_, v___x_1998_, v___x_1669_, v___x_2000_, v___x_1994_, v___x_2002_);
v___x_2004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2004_, 0, v___x_2003_);
lean_ctor_set(v___x_2004_, 1, v_a_1657_);
return v___x_2004_;
}
else
{
lean_object* v___x_2005_; uint8_t v___x_2006_; 
v___x_2005_ = l_Lean_Syntax_getArg(v___x_1978_, v___x_1662_);
lean_dec(v___x_1978_);
v___x_2006_ = l_Lean_Syntax_matchesNull(v___x_2005_, v___x_1668_);
if (v___x_2006_ == 0)
{
lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
lean_dec(v___x_1965_);
lean_dec(v___x_1938_);
lean_dec(v___x_1819_);
v___x_2007_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_2008_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_2006_);
v___x_2009_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2010_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2008_, 3);
v___x_2011_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2011_, 0, v___x_2008_);
lean_ctor_set(v___x_2011_, 1, v___x_2010_);
v___x_2012_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2013_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2013_, 0, v___x_2008_);
lean_ctor_set(v___x_2013_, 1, v___x_2012_);
v___x_2014_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2015_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2015_, 0, v___x_2008_);
lean_ctor_set(v___x_2015_, 1, v___x_2014_);
v___x_2016_ = l_Lean_Syntax_node5(v___x_2008_, v___x_2009_, v___x_2011_, v___x_1669_, v___x_2013_, v___x_2007_, v___x_2015_);
v___x_2017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2017_, 0, v___x_2016_);
lean_ctor_set(v___x_2017_, 1, v_a_1657_);
return v___x_2017_;
}
else
{
lean_object* v___x_2018_; uint8_t v___x_2019_; 
v___x_2018_ = l_Lean_Syntax_getArg(v___x_1965_, v___x_1662_);
lean_dec(v___x_1965_);
lean_inc(v___x_2018_);
v___x_2019_ = l_Lean_Syntax_matchesNull(v___x_2018_, v___x_1780_);
if (v___x_2019_ == 0)
{
lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; 
lean_dec(v___x_2018_);
lean_dec(v___x_1938_);
lean_dec(v___x_1819_);
v___x_2020_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_2021_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_2019_);
v___x_2022_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2023_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2021_, 3);
v___x_2024_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2024_, 0, v___x_2021_);
lean_ctor_set(v___x_2024_, 1, v___x_2023_);
v___x_2025_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2026_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2026_, 0, v___x_2021_);
lean_ctor_set(v___x_2026_, 1, v___x_2025_);
v___x_2027_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2028_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2028_, 0, v___x_2021_);
lean_ctor_set(v___x_2028_, 1, v___x_2027_);
v___x_2029_ = l_Lean_Syntax_node5(v___x_2021_, v___x_2022_, v___x_2024_, v___x_1669_, v___x_2026_, v___x_2020_, v___x_2028_);
v___x_2030_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2030_, 0, v___x_2029_);
lean_ctor_set(v___x_2030_, 1, v_a_1657_);
return v___x_2030_;
}
else
{
lean_object* v___x_2031_; uint8_t v___x_2032_; 
v___x_2031_ = l_Lean_Syntax_getArg(v___x_2018_, v___x_1668_);
v___x_2032_ = l_Lean_Syntax_matchesNull(v___x_2031_, v___x_1668_);
if (v___x_2032_ == 0)
{
lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; 
lean_dec(v___x_2018_);
lean_dec(v___x_1938_);
lean_dec(v___x_1819_);
v___x_2033_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_2034_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_2032_);
v___x_2035_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2036_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2034_, 3);
v___x_2037_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2037_, 0, v___x_2034_);
lean_ctor_set(v___x_2037_, 1, v___x_2036_);
v___x_2038_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2039_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2039_, 0, v___x_2034_);
lean_ctor_set(v___x_2039_, 1, v___x_2038_);
v___x_2040_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2041_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2041_, 0, v___x_2034_);
lean_ctor_set(v___x_2041_, 1, v___x_2040_);
v___x_2042_ = l_Lean_Syntax_node5(v___x_2034_, v___x_2035_, v___x_2037_, v___x_1669_, v___x_2039_, v___x_2033_, v___x_2041_);
v___x_2043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2043_, 0, v___x_2042_);
lean_ctor_set(v___x_2043_, 1, v_a_1657_);
return v___x_2043_;
}
else
{
lean_object* v___x_2044_; uint8_t v___x_2045_; 
v___x_2044_ = l_Lean_Syntax_getArg(v___x_2018_, v___x_1662_);
v___x_2045_ = l_Lean_Syntax_matchesNull(v___x_2044_, v___x_1668_);
if (v___x_2045_ == 0)
{
lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; 
lean_dec(v___x_2018_);
lean_dec(v___x_1938_);
lean_dec(v___x_1819_);
v___x_2046_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_2047_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_2045_);
v___x_2048_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2049_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2047_, 3);
v___x_2050_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2050_, 0, v___x_2047_);
lean_ctor_set(v___x_2050_, 1, v___x_2049_);
v___x_2051_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2052_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2052_, 0, v___x_2047_);
lean_ctor_set(v___x_2052_, 1, v___x_2051_);
v___x_2053_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2054_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2054_, 0, v___x_2047_);
lean_ctor_set(v___x_2054_, 1, v___x_2053_);
v___x_2055_ = l_Lean_Syntax_node5(v___x_2047_, v___x_2048_, v___x_2050_, v___x_1669_, v___x_2052_, v___x_2046_, v___x_2054_);
v___x_2056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2056_, 0, v___x_2055_);
lean_ctor_set(v___x_2056_, 1, v_a_1657_);
return v___x_2056_;
}
else
{
lean_object* v___x_2057_; uint8_t v___x_2058_; 
v___x_2057_ = l_Lean_Syntax_getArg(v___x_2018_, v___x_1664_);
lean_dec(v___x_2018_);
lean_inc(v___x_2057_);
v___x_2058_ = l_Lean_Syntax_isOfKind(v___x_2057_, v___x_1820_);
if (v___x_2058_ == 0)
{
lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; 
lean_dec(v___x_2057_);
lean_dec(v___x_1938_);
lean_dec(v___x_1819_);
v___x_2059_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_2060_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_2058_);
v___x_2061_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2062_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2060_, 3);
v___x_2063_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2063_, 0, v___x_2060_);
lean_ctor_set(v___x_2063_, 1, v___x_2062_);
v___x_2064_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2065_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2065_, 0, v___x_2060_);
lean_ctor_set(v___x_2065_, 1, v___x_2064_);
v___x_2066_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2067_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2067_, 0, v___x_2060_);
lean_ctor_set(v___x_2067_, 1, v___x_2066_);
v___x_2068_ = l_Lean_Syntax_node5(v___x_2060_, v___x_2061_, v___x_2063_, v___x_1669_, v___x_2065_, v___x_2059_, v___x_2067_);
v___x_2069_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2069_, 0, v___x_2068_);
lean_ctor_set(v___x_2069_, 1, v_a_1657_);
return v___x_2069_;
}
else
{
lean_object* v___x_2070_; uint8_t v___x_2071_; 
v___x_2070_ = l_Lean_Syntax_getArg(v___x_2057_, v___x_1662_);
v___x_2071_ = l_Lean_Syntax_matchesNull(v___x_2070_, v___x_1668_);
if (v___x_2071_ == 0)
{
lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___x_2082_; 
lean_dec(v___x_2057_);
lean_dec(v___x_1938_);
lean_dec(v___x_1819_);
v___x_2072_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_2073_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_2071_);
v___x_2074_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2075_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2073_, 3);
v___x_2076_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2076_, 0, v___x_2073_);
lean_ctor_set(v___x_2076_, 1, v___x_2075_);
v___x_2077_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2078_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2078_, 0, v___x_2073_);
lean_ctor_set(v___x_2078_, 1, v___x_2077_);
v___x_2079_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2080_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2080_, 0, v___x_2073_);
lean_ctor_set(v___x_2080_, 1, v___x_2079_);
v___x_2081_ = l_Lean_Syntax_node5(v___x_2073_, v___x_2074_, v___x_2076_, v___x_1669_, v___x_2078_, v___x_2072_, v___x_2080_);
v___x_2082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2082_, 0, v___x_2081_);
lean_ctor_set(v___x_2082_, 1, v_a_1657_);
return v___x_2082_;
}
else
{
lean_object* v___x_2083_; lean_object* v___x_2084_; uint8_t v___x_2085_; 
v___x_2083_ = l_Lean_Syntax_getArg(v___x_1669_, v___x_1780_);
v___x_2084_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__18));
lean_inc(v___x_2083_);
v___x_2085_ = l_Lean_Syntax_isOfKind(v___x_2083_, v___x_2084_);
if (v___x_2085_ == 0)
{
lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; 
lean_dec(v___x_2083_);
lean_dec(v___x_2057_);
lean_dec(v___x_1938_);
lean_dec(v___x_1819_);
v___x_2086_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_2087_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_2085_);
v___x_2088_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2089_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2087_, 3);
v___x_2090_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2090_, 0, v___x_2087_);
lean_ctor_set(v___x_2090_, 1, v___x_2089_);
v___x_2091_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2092_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2087_);
lean_ctor_set(v___x_2092_, 1, v___x_2091_);
v___x_2093_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2094_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2094_, 0, v___x_2087_);
lean_ctor_set(v___x_2094_, 1, v___x_2093_);
v___x_2095_ = l_Lean_Syntax_node5(v___x_2087_, v___x_2088_, v___x_2090_, v___x_1669_, v___x_2092_, v___x_2086_, v___x_2094_);
v___x_2096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2096_, 0, v___x_2095_);
lean_ctor_set(v___x_2096_, 1, v_a_1657_);
return v___x_2096_;
}
else
{
lean_object* v___x_2097_; uint8_t v___x_2098_; 
v___x_2097_ = l_Lean_Syntax_getArg(v___x_2083_, v___x_1668_);
lean_dec(v___x_2083_);
v___x_2098_ = l_Lean_Syntax_matchesNull(v___x_2097_, v___x_1668_);
if (v___x_2098_ == 0)
{
lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; 
lean_dec(v___x_2057_);
lean_dec(v___x_1938_);
lean_dec(v___x_1819_);
v___x_2099_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_2100_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_2098_);
v___x_2101_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2102_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2100_, 3);
v___x_2103_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2103_, 0, v___x_2100_);
lean_ctor_set(v___x_2103_, 1, v___x_2102_);
v___x_2104_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2105_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2105_, 0, v___x_2100_);
lean_ctor_set(v___x_2105_, 1, v___x_2104_);
v___x_2106_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2107_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2107_, 0, v___x_2100_);
lean_ctor_set(v___x_2107_, 1, v___x_2106_);
v___x_2108_ = l_Lean_Syntax_node5(v___x_2100_, v___x_2101_, v___x_2103_, v___x_1669_, v___x_2105_, v___x_2099_, v___x_2107_);
v___x_2109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2109_, 0, v___x_2108_);
lean_ctor_set(v___x_2109_, 1, v_a_1657_);
return v___x_2109_;
}
else
{
lean_object* v___x_2110_; uint8_t v___x_2111_; 
v___x_2110_ = l_Lean_Syntax_getArg(v___x_1669_, v___x_1964_);
v___x_2111_ = l_Lean_Syntax_matchesNull(v___x_2110_, v___x_1668_);
if (v___x_2111_ == 0)
{
lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; 
lean_dec(v___x_2057_);
lean_dec(v___x_1938_);
lean_dec(v___x_1819_);
v___x_2112_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_2113_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_2111_);
v___x_2114_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__5));
v___x_2115_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2113_, 3);
v___x_2116_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2116_, 0, v___x_2113_);
lean_ctor_set(v___x_2116_, 1, v___x_2115_);
v___x_2117_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2118_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2118_, 0, v___x_2113_);
lean_ctor_set(v___x_2118_, 1, v___x_2117_);
v___x_2119_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2120_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2120_, 0, v___x_2113_);
lean_ctor_set(v___x_2120_, 1, v___x_2119_);
v___x_2121_ = l_Lean_Syntax_node5(v___x_2113_, v___x_2114_, v___x_2116_, v___x_1669_, v___x_2118_, v___x_2112_, v___x_2120_);
v___x_2122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2122_, 0, v___x_2121_);
lean_ctor_set(v___x_2122_, 1, v_a_1657_);
return v___x_2122_;
}
else
{
lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___x_2126_; uint8_t v___x_2127_; lean_object* v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; lean_object* v___x_2144_; lean_object* v___x_2145_; 
lean_dec(v___x_1669_);
v___x_2123_ = l_Lean_Syntax_getArg(v___x_1819_, v___x_1664_);
lean_dec(v___x_1819_);
v___x_2124_ = l_Lean_Syntax_getArg(v___x_1938_, v___x_1664_);
lean_dec(v___x_1938_);
v___x_2125_ = l_Lean_Syntax_getArg(v___x_2057_, v___x_1664_);
lean_dec(v___x_2057_);
v___x_2126_ = l_Lean_Syntax_getArg(v___x_1663_, v___x_1662_);
lean_dec(v___x_1663_);
v___x_2127_ = 0;
v___x_2128_ = l_Lean_SourceInfo_fromRef(v_a_1656_, v___x_2127_);
v___x_2129_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___x2c___u27e7___closed__1));
v___x_2130_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__8));
lean_inc_n(v___x_2128_, 7);
v___x_2131_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2131_, 0, v___x_2128_);
lean_ctor_set(v___x_2131_, 1, v___x_2130_);
v___x_2132_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__2));
v___x_2133_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2133_, 0, v___x_2128_);
lean_ctor_set(v___x_2133_, 1, v___x_2132_);
v___x_2134_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__20));
v___x_2135_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__21));
v___x_2136_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2136_, 0, v___x_2128_);
lean_ctor_set(v___x_2136_, 1, v___x_2135_);
v___x_2137_ = ((lean_object*)(l_Std_Internal_Sat_AIG_Cache_empty___auto__1___closed__9));
lean_inc_ref_n(v___x_2133_, 2);
v___x_2138_ = l_Lean_Syntax_node3(v___x_2128_, v___x_2137_, v___x_2124_, v___x_2133_, v___x_2125_);
v___x_2139_ = ((lean_object*)(l_Std_Internal_Sat_AIG_unexpandDenote___closed__22));
v___x_2140_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2140_, 0, v___x_2128_);
lean_ctor_set(v___x_2140_, 1, v___x_2139_);
v___x_2141_ = l_Lean_Syntax_node3(v___x_2128_, v___x_2134_, v___x_2136_, v___x_2138_, v___x_2140_);
v___x_2142_ = ((lean_object*)(l_Std_Internal_Sat_AIG_term_u27e6___x2c___u27e7___closed__18));
v___x_2143_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2143_, 0, v___x_2128_);
lean_ctor_set(v___x_2143_, 1, v___x_2142_);
v___x_2144_ = l_Lean_Syntax_node7(v___x_2128_, v___x_2129_, v___x_2131_, v___x_2123_, v___x_2133_, v___x_2141_, v___x_2133_, v___x_2126_, v___x_2143_);
v___x_2145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2145_, 0, v___x_2144_);
lean_ctor_set(v___x_2145_, 1, v_a_1657_);
return v___x_2145_;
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
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_unexpandDenote___boxed(lean_object* v_x_2146_, lean_object* v_a_2147_, lean_object* v_a_2148_){
_start:
{
lean_object* v_res_2149_; 
v_res_2149_ = l_Std_Internal_Sat_AIG_unexpandDenote(v_x_2146_, v_a_2147_, v_a_2148_);
lean_dec(v_a_2147_);
return v_res_2149_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_isConstant___redArg(lean_object* v_aig_2150_, lean_object* v_ref_2151_, uint8_t v_b_2152_){
_start:
{
lean_object* v_gate_2153_; uint8_t v_invert_2154_; lean_object* v_decls_2155_; lean_object* v_decl_2156_; 
v_gate_2153_ = lean_ctor_get(v_ref_2151_, 0);
v_invert_2154_ = lean_ctor_get_uint8(v_ref_2151_, sizeof(void*)*1);
v_decls_2155_ = lean_ctor_get(v_aig_2150_, 0);
v_decl_2156_ = lean_array_fget_borrowed(v_decls_2155_, v_gate_2153_);
if (lean_obj_tag(v_decl_2156_) == 0)
{
if (v_b_2152_ == 0)
{
if (v_invert_2154_ == 0)
{
uint8_t v___x_2157_; 
v___x_2157_ = 1;
return v___x_2157_;
}
else
{
return v_b_2152_;
}
}
else
{
return v_invert_2154_;
}
}
else
{
uint8_t v___x_2158_; 
v___x_2158_ = 0;
return v___x_2158_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_isConstant___redArg___boxed(lean_object* v_aig_2159_, lean_object* v_ref_2160_, lean_object* v_b_2161_){
_start:
{
uint8_t v_b_boxed_2162_; uint8_t v_res_2163_; lean_object* v_r_2164_; 
v_b_boxed_2162_ = lean_unbox(v_b_2161_);
v_res_2163_ = l_Std_Internal_Sat_AIG_isConstant___redArg(v_aig_2159_, v_ref_2160_, v_b_boxed_2162_);
lean_dec_ref(v_ref_2160_);
lean_dec_ref(v_aig_2159_);
v_r_2164_ = lean_box(v_res_2163_);
return v_r_2164_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_Sat_AIG_isConstant(lean_object* v_00_u03b1_2165_, lean_object* v_inst_2166_, lean_object* v_inst_2167_, lean_object* v_aig_2168_, lean_object* v_ref_2169_, uint8_t v_b_2170_){
_start:
{
uint8_t v___x_2171_; 
v___x_2171_ = l_Std_Internal_Sat_AIG_isConstant___redArg(v_aig_2168_, v_ref_2169_, v_b_2170_);
return v___x_2171_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_isConstant___boxed(lean_object* v_00_u03b1_2172_, lean_object* v_inst_2173_, lean_object* v_inst_2174_, lean_object* v_aig_2175_, lean_object* v_ref_2176_, lean_object* v_b_2177_){
_start:
{
uint8_t v_b_boxed_2178_; uint8_t v_res_2179_; lean_object* v_r_2180_; 
v_b_boxed_2178_ = lean_unbox(v_b_2177_);
v_res_2179_ = l_Std_Internal_Sat_AIG_isConstant(v_00_u03b1_2172_, v_inst_2173_, v_inst_2174_, v_aig_2175_, v_ref_2176_, v_b_boxed_2178_);
lean_dec_ref(v_ref_2176_);
lean_dec_ref(v_aig_2175_);
lean_dec_ref(v_inst_2174_);
lean_dec_ref(v_inst_2173_);
v_r_2180_ = lean_box(v_res_2179_);
return v_r_2180_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant___redArg(lean_object* v_aig_2181_, lean_object* v_ref_2182_){
_start:
{
lean_object* v_gate_2183_; uint8_t v_invert_2184_; lean_object* v_decls_2185_; lean_object* v_decl_2186_; 
v_gate_2183_ = lean_ctor_get(v_ref_2182_, 0);
v_invert_2184_ = lean_ctor_get_uint8(v_ref_2182_, sizeof(void*)*1);
v_decls_2185_ = lean_ctor_get(v_aig_2181_, 0);
v_decl_2186_ = lean_array_fget_borrowed(v_decls_2185_, v_gate_2183_);
if (lean_obj_tag(v_decl_2186_) == 0)
{
lean_object* v___x_2187_; lean_object* v___x_2188_; 
v___x_2187_ = lean_box(v_invert_2184_);
v___x_2188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2188_, 0, v___x_2187_);
return v___x_2188_;
}
else
{
lean_object* v___x_2189_; 
v___x_2189_ = lean_box(0);
return v___x_2189_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant___redArg___boxed(lean_object* v_aig_2190_, lean_object* v_ref_2191_){
_start:
{
lean_object* v_res_2192_; 
v_res_2192_ = l_Std_Internal_Sat_AIG_getConstant___redArg(v_aig_2190_, v_ref_2191_);
lean_dec_ref(v_ref_2191_);
lean_dec_ref(v_aig_2190_);
return v_res_2192_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant(lean_object* v_00_u03b1_2193_, lean_object* v_inst_2194_, lean_object* v_inst_2195_, lean_object* v_aig_2196_, lean_object* v_ref_2197_){
_start:
{
lean_object* v___x_2198_; 
v___x_2198_ = l_Std_Internal_Sat_AIG_getConstant___redArg(v_aig_2196_, v_ref_2197_);
return v___x_2198_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_getConstant___boxed(lean_object* v_00_u03b1_2199_, lean_object* v_inst_2200_, lean_object* v_inst_2201_, lean_object* v_aig_2202_, lean_object* v_ref_2203_){
_start:
{
lean_object* v_res_2204_; 
v_res_2204_ = l_Std_Internal_Sat_AIG_getConstant(v_00_u03b1_2199_, v_inst_2200_, v_inst_2201_, v_aig_2202_, v_ref_2203_);
lean_dec_ref(v_ref_2203_);
lean_dec_ref(v_aig_2202_);
lean_dec_ref(v_inst_2201_);
lean_dec_ref(v_inst_2200_);
return v_res_2204_;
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
