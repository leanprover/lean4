// Lean compiler output
// Module: Std.Internal.Sat.AIG.CNF
// Imports: public import Std.Internal.Sat.CNF public import Std.Internal.Sat.AIG.Lemmas import Init.ByCases import Init.Omega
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
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_byte_array_push(lean_object*, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_ByteArray_empty;
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_nat_land(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_lxor(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t l_Std_Internal_Sat_AIG_denote___redArg(lean_object*, lean_object*);
uint8_t l_Std_Internal_Sat_CNF_eval___redArg(lean_object*, lean_object*);
uint8_t l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Internal_Sat_AIG_instHashableDecl_hash___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
static const lean_array_object l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__0 = (const lean_object*)&l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__0_value;
static lean_once_cell_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__1;
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF(lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_iteToCNF___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_iteToCNF___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_iteToCNF(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_iteToCNF___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_cnfSatAssignment___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_cnfSatAssignment___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_cnfSatAssignment(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_cnfSatAssignment___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_cast___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_cast___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_cast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_cast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___boxed(lean_object**);
static const lean_array_object l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_cast___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_cast___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_cast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_cast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___boxed(lean_object**);
LEAN_EXPORT uint8_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_eval___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_eval___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_eval(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_eval___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___boxed(lean_object**);
static const lean_array_object l_Std_Internal_Sat_AIG_toCNF___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Internal_Sat_AIG_toCNF___redArg___closed__0 = (const lean_object*)&l_Std_Internal_Sat_AIG_toCNF___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__1(void){
_start:
{
uint8_t v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; 
v___x_3_ = 0;
v___x_4_ = l_ByteArray_empty;
v___x_5_ = lean_byte_array_push(v___x_4_, v___x_3_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg(lean_object* v_output_6_){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_7_ = ((lean_object*)(l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__0));
v___x_8_ = lean_array_push(v___x_7_, v_output_6_);
v___x_9_ = lean_obj_once(&l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__1, &l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__1_once, _init_l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__1);
v___x_10_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_10_, 0, v___x_8_);
lean_ctor_set(v___x_10_, 1, v___x_9_);
v___x_11_ = lean_array_push(v___x_7_, v___x_10_);
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF(lean_object* v_00_u03b1_12_, lean_object* v_output_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg(v_output_13_);
return v___x_14_;
}
}
static lean_object* _init_l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg___closed__0(void){
_start:
{
uint8_t v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; 
v___x_15_ = 1;
v___x_16_ = l_ByteArray_empty;
v___x_17_ = lean_byte_array_push(v___x_16_, v___x_15_);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg(lean_object* v_output_18_, lean_object* v_lhs_19_, lean_object* v_rhs_20_, uint8_t v_linv_21_, uint8_t v_rinv_22_){
_start:
{
lean_object* v___y_24_; lean_object* v___y_25_; lean_object* v___y_26_; uint8_t v___y_27_; lean_object* v___x_31_; lean_object* v___x_32_; uint8_t v___x_33_; lean_object* v___y_35_; lean_object* v___y_36_; uint8_t v___y_37_; lean_object* v___y_38_; uint8_t v___y_39_; lean_object* v___x_42_; lean_object* v___y_44_; lean_object* v___y_45_; lean_object* v___y_46_; uint8_t v___y_47_; lean_object* v___y_54_; uint8_t v___y_55_; 
v___x_31_ = ((lean_object*)(l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__0));
v___x_32_ = lean_array_push(v___x_31_, v_output_18_);
v___x_33_ = 0;
v___x_42_ = lean_obj_once(&l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__1, &l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__1_once, _init_l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__1);
if (v_linv_21_ == 0)
{
lean_object* v___x_62_; uint8_t v___x_63_; 
lean_inc_ref(v___x_32_);
v___x_62_ = lean_array_push(v___x_32_, v_lhs_19_);
v___x_63_ = 1;
v___y_54_ = v___x_62_;
v___y_55_ = v___x_63_;
goto v___jp_53_;
}
else
{
lean_object* v___x_64_; 
lean_inc_ref(v___x_32_);
v___x_64_ = lean_array_push(v___x_32_, v_lhs_19_);
v___y_54_ = v___x_64_;
v___y_55_ = v___x_33_;
goto v___jp_53_;
}
v___jp_23_:
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_28_ = lean_byte_array_push(v___y_25_, v___y_27_);
v___x_29_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_29_, 0, v___y_24_);
lean_ctor_set(v___x_29_, 1, v___x_28_);
v___x_30_ = lean_array_push(v___y_26_, v___x_29_);
return v___x_30_;
}
v___jp_34_:
{
lean_object* v___x_40_; lean_object* v___x_41_; 
lean_inc_ref(v___y_38_);
v___x_40_ = lean_byte_array_push(v___y_38_, v___y_39_);
v___x_41_ = lean_array_push(v___y_35_, v_rhs_20_);
if (v_rinv_22_ == 0)
{
v___y_24_ = v___x_41_;
v___y_25_ = v___x_40_;
v___y_26_ = v___y_36_;
v___y_27_ = v___x_33_;
goto v___jp_23_;
}
else
{
v___y_24_ = v___x_41_;
v___y_25_ = v___x_40_;
v___y_26_ = v___y_36_;
v___y_27_ = v___y_37_;
goto v___jp_23_;
}
}
v___jp_43_:
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; uint8_t v___x_51_; lean_object* v___x_52_; 
v___x_48_ = lean_byte_array_push(v___x_42_, v___y_47_);
v___x_49_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_49_, 0, v___y_44_);
lean_ctor_set(v___x_49_, 1, v___x_48_);
v___x_50_ = lean_array_push(v___y_46_, v___x_49_);
v___x_51_ = 1;
v___x_52_ = lean_obj_once(&l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg___closed__0, &l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg___closed__0_once, _init_l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg___closed__0);
if (v_linv_21_ == 0)
{
v___y_35_ = v___y_45_;
v___y_36_ = v___x_50_;
v___y_37_ = v___x_51_;
v___y_38_ = v___x_52_;
v___y_39_ = v___x_33_;
goto v___jp_34_;
}
else
{
v___y_35_ = v___y_45_;
v___y_36_ = v___x_50_;
v___y_37_ = v___x_51_;
v___y_38_ = v___x_52_;
v___y_39_ = v___x_51_;
goto v___jp_34_;
}
}
v___jp_53_:
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_56_ = lean_byte_array_push(v___x_42_, v___y_55_);
lean_inc_ref(v___y_54_);
v___x_57_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_57_, 0, v___y_54_);
lean_ctor_set(v___x_57_, 1, v___x_56_);
v___x_58_ = lean_array_push(v___x_31_, v___x_57_);
if (v_rinv_22_ == 0)
{
lean_object* v___x_59_; uint8_t v___x_60_; 
lean_inc(v_rhs_20_);
v___x_59_ = lean_array_push(v___x_32_, v_rhs_20_);
v___x_60_ = 1;
v___y_44_ = v___x_59_;
v___y_45_ = v___y_54_;
v___y_46_ = v___x_58_;
v___y_47_ = v___x_60_;
goto v___jp_43_;
}
else
{
lean_object* v___x_61_; 
lean_inc(v_rhs_20_);
v___x_61_ = lean_array_push(v___x_32_, v_rhs_20_);
v___y_44_ = v___x_61_;
v___y_45_ = v___y_54_;
v___y_46_ = v___x_58_;
v___y_47_ = v___x_33_;
goto v___jp_43_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg___boxed(lean_object* v_output_65_, lean_object* v_lhs_66_, lean_object* v_rhs_67_, lean_object* v_linv_68_, lean_object* v_rinv_69_){
_start:
{
uint8_t v_linv_boxed_70_; uint8_t v_rinv_boxed_71_; lean_object* v_res_72_; 
v_linv_boxed_70_ = lean_unbox(v_linv_68_);
v_rinv_boxed_71_ = lean_unbox(v_rinv_69_);
v_res_72_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg(v_output_65_, v_lhs_66_, v_rhs_67_, v_linv_boxed_70_, v_rinv_boxed_71_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF(lean_object* v_00_u03b1_73_, lean_object* v_output_74_, lean_object* v_lhs_75_, lean_object* v_rhs_76_, uint8_t v_linv_77_, uint8_t v_rinv_78_){
_start:
{
lean_object* v___x_79_; 
v___x_79_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg(v_output_74_, v_lhs_75_, v_rhs_76_, v_linv_77_, v_rinv_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___boxed(lean_object* v_00_u03b1_80_, lean_object* v_output_81_, lean_object* v_lhs_82_, lean_object* v_rhs_83_, lean_object* v_linv_84_, lean_object* v_rinv_85_){
_start:
{
uint8_t v_linv_boxed_86_; uint8_t v_rinv_boxed_87_; lean_object* v_res_88_; 
v_linv_boxed_86_ = lean_unbox(v_linv_84_);
v_rinv_boxed_87_ = lean_unbox(v_rinv_85_);
v_res_88_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF(v_00_u03b1_80_, v_output_81_, v_lhs_82_, v_rhs_83_, v_linv_boxed_86_, v_rinv_boxed_87_);
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_iteToCNF___redArg(lean_object* v_output_89_, lean_object* v_cond_90_, lean_object* v_ifTrue_91_, lean_object* v_ifFalse_92_, uint8_t v_cinv_93_, uint8_t v_tinv_94_, uint8_t v_finv_95_){
_start:
{
uint8_t v___y_97_; lean_object* v___y_98_; lean_object* v___y_99_; lean_object* v___y_100_; uint8_t v___y_101_; lean_object* v___y_107_; lean_object* v___y_108_; uint8_t v___y_109_; lean_object* v___y_110_; uint8_t v___y_111_; uint8_t v___y_112_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___y_122_; uint8_t v___y_123_; uint8_t v___y_124_; uint8_t v___y_125_; lean_object* v___y_129_; lean_object* v___y_130_; lean_object* v___y_131_; uint8_t v___y_132_; uint8_t v___y_133_; lean_object* v___y_140_; lean_object* v___y_141_; uint8_t v___y_142_; uint8_t v___y_151_; 
v___x_118_ = ((lean_object*)(l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg___closed__0));
v___x_119_ = l_ByteArray_empty;
v___x_120_ = lean_array_push(v___x_118_, v_cond_90_);
if (v_cinv_93_ == 0)
{
uint8_t v___x_156_; 
v___x_156_ = 0;
v___y_151_ = v___x_156_;
goto v___jp_150_;
}
else
{
uint8_t v___x_157_; 
v___x_157_ = 1;
v___y_151_ = v___x_157_;
goto v___jp_150_;
}
v___jp_96_:
{
lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_102_ = lean_byte_array_push(v___y_98_, v___y_101_);
v___x_103_ = lean_byte_array_push(v___x_102_, v___y_97_);
v___x_104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_104_, 0, v___y_99_);
lean_ctor_set(v___x_104_, 1, v___x_103_);
v___x_105_ = lean_array_push(v___y_100_, v___x_104_);
return v___x_105_;
}
v___jp_106_:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
lean_inc_ref(v___y_110_);
v___x_113_ = lean_byte_array_push(v___y_110_, v___y_112_);
v___x_114_ = lean_array_push(v___y_108_, v_output_89_);
v___x_115_ = lean_byte_array_push(v___x_113_, v___y_111_);
lean_inc_ref(v___x_114_);
v___x_116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_116_, 0, v___x_114_);
lean_ctor_set(v___x_116_, 1, v___x_115_);
v___x_117_ = lean_array_push(v___y_107_, v___x_116_);
if (v_finv_95_ == 0)
{
v___y_97_ = v___y_109_;
v___y_98_ = v___y_110_;
v___y_99_ = v___x_114_;
v___y_100_ = v___x_117_;
v___y_101_ = v___y_111_;
goto v___jp_96_;
}
else
{
v___y_97_ = v___y_109_;
v___y_98_ = v___y_110_;
v___y_99_ = v___x_114_;
v___y_100_ = v___x_117_;
v___y_101_ = v___y_109_;
goto v___jp_96_;
}
}
v___jp_121_:
{
lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_126_ = lean_byte_array_push(v___x_119_, v___y_125_);
v___x_127_ = lean_array_push(v___x_120_, v_ifFalse_92_);
if (v_finv_95_ == 0)
{
v___y_107_ = v___y_122_;
v___y_108_ = v___x_127_;
v___y_109_ = v___y_123_;
v___y_110_ = v___x_126_;
v___y_111_ = v___y_124_;
v___y_112_ = v___y_123_;
goto v___jp_106_;
}
else
{
v___y_107_ = v___y_122_;
v___y_108_ = v___x_127_;
v___y_109_ = v___y_123_;
v___y_110_ = v___x_126_;
v___y_111_ = v___y_124_;
v___y_112_ = v___y_124_;
goto v___jp_106_;
}
}
v___jp_128_:
{
lean_object* v___x_134_; uint8_t v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
v___x_134_ = lean_byte_array_push(v___y_129_, v___y_133_);
v___x_135_ = 0;
v___x_136_ = lean_byte_array_push(v___x_134_, v___x_135_);
v___x_137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_137_, 0, v___y_131_);
lean_ctor_set(v___x_137_, 1, v___x_136_);
v___x_138_ = lean_array_push(v___y_130_, v___x_137_);
if (v_cinv_93_ == 0)
{
v___y_122_ = v___x_138_;
v___y_123_ = v___x_135_;
v___y_124_ = v___y_132_;
v___y_125_ = v___y_132_;
goto v___jp_121_;
}
else
{
v___y_122_ = v___x_138_;
v___y_123_ = v___x_135_;
v___y_124_ = v___y_132_;
v___y_125_ = v___x_135_;
goto v___jp_121_;
}
}
v___jp_139_:
{
lean_object* v___x_143_; lean_object* v___x_144_; uint8_t v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; 
lean_inc_ref(v___y_140_);
v___x_143_ = lean_byte_array_push(v___y_140_, v___y_142_);
lean_inc(v_output_89_);
v___x_144_ = lean_array_push(v___y_141_, v_output_89_);
v___x_145_ = 1;
v___x_146_ = lean_byte_array_push(v___x_143_, v___x_145_);
lean_inc_ref(v___x_144_);
v___x_147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_147_, 0, v___x_144_);
lean_ctor_set(v___x_147_, 1, v___x_146_);
v___x_148_ = lean_array_push(v___x_118_, v___x_147_);
if (v_tinv_94_ == 0)
{
v___y_129_ = v___y_140_;
v___y_130_ = v___x_148_;
v___y_131_ = v___x_144_;
v___y_132_ = v___x_145_;
v___y_133_ = v___x_145_;
goto v___jp_128_;
}
else
{
uint8_t v___x_149_; 
v___x_149_ = 0;
v___y_129_ = v___y_140_;
v___y_130_ = v___x_148_;
v___y_131_ = v___x_144_;
v___y_132_ = v___x_145_;
v___y_133_ = v___x_149_;
goto v___jp_128_;
}
}
v___jp_150_:
{
lean_object* v___x_152_; lean_object* v___x_153_; 
v___x_152_ = lean_byte_array_push(v___x_119_, v___y_151_);
lean_inc_ref(v___x_120_);
v___x_153_ = lean_array_push(v___x_120_, v_ifTrue_91_);
if (v_tinv_94_ == 0)
{
uint8_t v___x_154_; 
v___x_154_ = 0;
v___y_140_ = v___x_152_;
v___y_141_ = v___x_153_;
v___y_142_ = v___x_154_;
goto v___jp_139_;
}
else
{
uint8_t v___x_155_; 
v___x_155_ = 1;
v___y_140_ = v___x_152_;
v___y_141_ = v___x_153_;
v___y_142_ = v___x_155_;
goto v___jp_139_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_iteToCNF___redArg___boxed(lean_object* v_output_158_, lean_object* v_cond_159_, lean_object* v_ifTrue_160_, lean_object* v_ifFalse_161_, lean_object* v_cinv_162_, lean_object* v_tinv_163_, lean_object* v_finv_164_){
_start:
{
uint8_t v_cinv_boxed_165_; uint8_t v_tinv_boxed_166_; uint8_t v_finv_boxed_167_; lean_object* v_res_168_; 
v_cinv_boxed_165_ = lean_unbox(v_cinv_162_);
v_tinv_boxed_166_ = lean_unbox(v_tinv_163_);
v_finv_boxed_167_ = lean_unbox(v_finv_164_);
v_res_168_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_iteToCNF___redArg(v_output_158_, v_cond_159_, v_ifTrue_160_, v_ifFalse_161_, v_cinv_boxed_165_, v_tinv_boxed_166_, v_finv_boxed_167_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_iteToCNF(lean_object* v_00_u03b1_169_, lean_object* v_output_170_, lean_object* v_cond_171_, lean_object* v_ifTrue_172_, lean_object* v_ifFalse_173_, uint8_t v_cinv_174_, uint8_t v_tinv_175_, uint8_t v_finv_176_){
_start:
{
lean_object* v___x_177_; 
v___x_177_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_iteToCNF___redArg(v_output_170_, v_cond_171_, v_ifTrue_172_, v_ifFalse_173_, v_cinv_174_, v_tinv_175_, v_finv_176_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_iteToCNF___boxed(lean_object* v_00_u03b1_178_, lean_object* v_output_179_, lean_object* v_cond_180_, lean_object* v_ifTrue_181_, lean_object* v_ifFalse_182_, lean_object* v_cinv_183_, lean_object* v_tinv_184_, lean_object* v_finv_185_){
_start:
{
uint8_t v_cinv_boxed_186_; uint8_t v_tinv_boxed_187_; uint8_t v_finv_boxed_188_; lean_object* v_res_189_; 
v_cinv_boxed_186_ = lean_unbox(v_cinv_183_);
v_tinv_boxed_187_ = lean_unbox(v_tinv_184_);
v_finv_boxed_188_ = lean_unbox(v_finv_185_);
v_res_189_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_iteToCNF(v_00_u03b1_178_, v_output_179_, v_cond_180_, v_ifTrue_181_, v_ifFalse_182_, v_cinv_boxed_186_, v_tinv_boxed_187_, v_finv_boxed_188_);
return v_res_189_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign___redArg___lam__0(lean_object* v_inst_190_, lean_object* v_a_191_, lean_object* v_b_192_){
_start:
{
uint8_t v___x_193_; 
v___x_193_ = l_Std_Internal_Sat_AIG_instDecidableEqDecl_decEq___redArg(v_inst_190_, v_a_191_, v_b_192_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign___redArg___lam__0___boxed(lean_object* v_inst_194_, lean_object* v_a_195_, lean_object* v_b_196_){
_start:
{
uint8_t v_res_197_; lean_object* v_r_198_; 
v_res_197_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign___redArg___lam__0(v_inst_194_, v_a_195_, v_b_196_);
v_r_198_ = lean_box(v_res_197_);
return v_r_198_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign___redArg(lean_object* v_inst_199_, lean_object* v_inst_200_, lean_object* v_aig_201_, lean_object* v_assign_202_, lean_object* v_a_203_){
_start:
{
lean_object* v_cache_204_; lean_object* v___f_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___f_208_; lean_object* v___x_209_; 
v_cache_204_ = lean_ctor_get(v_aig_201_, 1);
v___f_205_ = lean_alloc_closure((void*)(l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_205_, 0, v_inst_200_);
v___x_206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_206_, 0, v_a_203_);
v___x_207_ = lean_alloc_closure((void*)(l_Std_Internal_Sat_AIG_instHashableDecl_hash___boxed), 3, 2);
lean_closure_set(v___x_207_, 0, lean_box(0));
lean_closure_set(v___x_207_, 1, v_inst_199_);
v___f_208_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_208_, 0, v___f_205_);
v___x_209_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_208_, v___x_207_, v_cache_204_, v___x_206_);
if (!lean_is_scalar(v___x_209_))
{
lean_object* v_val_211_; lean_object* v___x_212_; uint8_t v___x_213_; 
v_val_211_ = lean_ctor_get(v___x_209_, 0);
lean_inc(v_val_211_);
lean_dec_ref_known(v___x_209_, 1);
v___x_212_ = lean_apply_1(v_assign_202_, v_val_211_);
v___x_213_ = lean_unbox(v___x_212_);
return v___x_213_;
}
else
{
uint8_t v___x_210_; 
lean_dec_ref(v_assign_202_);
v___x_210_ = 0;
return v___x_210_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign___redArg___boxed(lean_object* v_inst_214_, lean_object* v_inst_215_, lean_object* v_aig_216_, lean_object* v_assign_217_, lean_object* v_a_218_){
_start:
{
uint8_t v_res_219_; lean_object* v_r_220_; 
v_res_219_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign___redArg(v_inst_214_, v_inst_215_, v_aig_216_, v_assign_217_, v_a_218_);
lean_dec_ref(v_aig_216_);
v_r_220_ = lean_box(v_res_219_);
return v_r_220_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign(lean_object* v_00_u03b1_221_, lean_object* v_inst_222_, lean_object* v_inst_223_, lean_object* v_aig_224_, lean_object* v_assign_225_, lean_object* v_a_226_){
_start:
{
uint8_t v___x_227_; 
v___x_227_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign___redArg(v_inst_222_, v_inst_223_, v_aig_224_, v_assign_225_, v_a_226_);
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign___boxed(lean_object* v_00_u03b1_228_, lean_object* v_inst_229_, lean_object* v_inst_230_, lean_object* v_aig_231_, lean_object* v_assign_232_, lean_object* v_a_233_){
_start:
{
uint8_t v_res_234_; lean_object* v_r_235_; 
v_res_234_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_projectLeftAssign(v_00_u03b1_228_, v_inst_229_, v_inst_230_, v_aig_231_, v_assign_232_, v_a_233_);
lean_dec_ref(v_aig_231_);
v_r_235_ = lean_box(v_res_234_);
return v_r_235_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_cnfSatAssignment___redArg(lean_object* v_aig_236_, lean_object* v_assign1_237_, lean_object* v_idx_238_){
_start:
{
lean_object* v_decls_239_; lean_object* v___x_240_; uint8_t v___x_241_; 
v_decls_239_ = lean_ctor_get(v_aig_236_, 0);
v___x_240_ = lean_array_get_size(v_decls_239_);
v___x_241_ = lean_nat_dec_lt(v_idx_238_, v___x_240_);
if (v___x_241_ == 0)
{
lean_dec(v_idx_238_);
lean_dec_ref(v_assign1_237_);
lean_dec_ref(v_aig_236_);
return v___x_241_;
}
else
{
uint8_t v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; uint8_t v___x_245_; 
v___x_242_ = 0;
v___x_243_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_243_, 0, v_idx_238_);
lean_ctor_set_uint8(v___x_243_, sizeof(void*)*1, v___x_242_);
v___x_244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_244_, 0, v_aig_236_);
lean_ctor_set(v___x_244_, 1, v___x_243_);
v___x_245_ = l_Std_Internal_Sat_AIG_denote___redArg(v_assign1_237_, v___x_244_);
lean_dec_ref_known(v___x_244_, 2);
return v___x_245_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_cnfSatAssignment___redArg___boxed(lean_object* v_aig_246_, lean_object* v_assign1_247_, lean_object* v_idx_248_){
_start:
{
uint8_t v_res_249_; lean_object* v_r_250_; 
v_res_249_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_cnfSatAssignment___redArg(v_aig_246_, v_assign1_247_, v_idx_248_);
v_r_250_ = lean_box(v_res_249_);
return v_r_250_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_cnfSatAssignment(lean_object* v_00_u03b1_251_, lean_object* v_inst_252_, lean_object* v_inst_253_, lean_object* v_aig_254_, lean_object* v_assign1_255_, lean_object* v_idx_256_){
_start:
{
uint8_t v___x_257_; 
v___x_257_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_cnfSatAssignment___redArg(v_aig_254_, v_assign1_255_, v_idx_256_);
return v___x_257_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_cnfSatAssignment___boxed(lean_object* v_00_u03b1_258_, lean_object* v_inst_259_, lean_object* v_inst_260_, lean_object* v_aig_261_, lean_object* v_assign1_262_, lean_object* v_idx_263_){
_start:
{
uint8_t v_res_264_; lean_object* v_r_265_; 
v_res_264_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_cnfSatAssignment(v_00_u03b1_258_, v_inst_259_, v_inst_260_, v_aig_261_, v_assign1_262_, v_idx_263_);
lean_dec_ref(v_inst_260_);
lean_dec_ref(v_inst_259_);
v_r_265_ = lean_box(v_res_264_);
return v_r_265_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___redArg(lean_object* v_aig_266_){
_start:
{
lean_object* v_decls_267_; lean_object* v___x_268_; uint8_t v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; 
v_decls_267_ = lean_ctor_get(v_aig_266_, 0);
v___x_268_ = lean_array_get_size(v_decls_267_);
v___x_269_ = 0;
v___x_270_ = lean_box(v___x_269_);
v___x_271_ = lean_mk_array(v___x_268_, v___x_270_);
return v___x_271_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___redArg___boxed(lean_object* v_aig_272_){
_start:
{
lean_object* v_res_273_; 
v_res_273_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___redArg(v_aig_272_);
lean_dec_ref(v_aig_272_);
return v_res_273_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init(lean_object* v_00_u03b1_274_, lean_object* v_inst_275_, lean_object* v_inst_276_, lean_object* v_aig_277_){
_start:
{
lean_object* v___x_278_; 
v___x_278_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___redArg(v_aig_277_);
return v___x_278_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___boxed(lean_object* v_00_u03b1_279_, lean_object* v_inst_280_, lean_object* v_inst_281_, lean_object* v_aig_282_){
_start:
{
lean_object* v_res_283_; 
v_res_283_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init(v_00_u03b1_279_, v_inst_280_, v_inst_281_, v_aig_282_);
lean_dec_ref(v_aig_282_);
lean_dec_ref(v_inst_281_);
lean_dec_ref(v_inst_280_);
return v_res_283_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_cast___redArg(lean_object* v_aig2_284_, lean_object* v_cache_285_){
_start:
{
lean_object* v_decls_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; uint8_t v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; 
v_decls_286_ = lean_ctor_get(v_aig2_284_, 0);
v___x_287_ = lean_array_get_size(v_decls_286_);
v___x_288_ = lean_array_get_size(v_cache_285_);
v___x_289_ = lean_nat_sub(v___x_287_, v___x_288_);
v___x_290_ = 0;
v___x_291_ = lean_box(v___x_290_);
v___x_292_ = lean_mk_array(v___x_289_, v___x_291_);
v___x_293_ = l_Array_append___redArg(v_cache_285_, v___x_292_);
lean_dec_ref(v___x_292_);
return v___x_293_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_cast___redArg___boxed(lean_object* v_aig2_294_, lean_object* v_cache_295_){
_start:
{
lean_object* v_res_296_; 
v_res_296_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_cast___redArg(v_aig2_294_, v_cache_295_);
lean_dec_ref(v_aig2_294_);
return v_res_296_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_cast(lean_object* v_00_u03b1_297_, lean_object* v_inst_298_, lean_object* v_inst_299_, lean_object* v_cnf_300_, lean_object* v_aig1_301_, lean_object* v_aig2_302_, lean_object* v_cache_303_, lean_object* v_hprefix_304_){
_start:
{
lean_object* v___x_305_; 
v___x_305_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_cast___redArg(v_aig2_302_, v_cache_303_);
return v___x_305_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_cast___boxed(lean_object* v_00_u03b1_306_, lean_object* v_inst_307_, lean_object* v_inst_308_, lean_object* v_cnf_309_, lean_object* v_aig1_310_, lean_object* v_aig2_311_, lean_object* v_cache_312_, lean_object* v_hprefix_313_){
_start:
{
lean_object* v_res_314_; 
v_res_314_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_cast(v_00_u03b1_306_, v_inst_307_, v_inst_308_, v_cnf_309_, v_aig1_310_, v_aig2_311_, v_cache_312_, v_hprefix_313_);
lean_dec_ref(v_aig2_311_);
lean_dec_ref(v_aig1_310_);
lean_dec_ref(v_cnf_309_);
lean_dec_ref(v_inst_308_);
lean_dec_ref(v_inst_307_);
return v_res_314_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___redArg(lean_object* v_cache_315_, lean_object* v_idx_316_){
_start:
{
uint8_t v___x_317_; lean_object* v___x_318_; lean_object* v_out_319_; 
v___x_317_ = 1;
v___x_318_ = lean_box(v___x_317_);
v_out_319_ = lean_array_fset(v_cache_315_, v_idx_316_, v___x_318_);
return v_out_319_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___redArg___boxed(lean_object* v_cache_320_, lean_object* v_idx_321_){
_start:
{
lean_object* v_res_322_; 
v_res_322_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___redArg(v_cache_320_, v_idx_321_);
lean_dec(v_idx_321_);
return v_res_322_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse(lean_object* v_00_u03b1_323_, lean_object* v_inst_324_, lean_object* v_inst_325_, lean_object* v_aig_326_, lean_object* v_cnf_327_, lean_object* v_cache_328_, lean_object* v_idx_329_, lean_object* v_h_330_, lean_object* v_htip_331_){
_start:
{
lean_object* v___x_332_; 
v___x_332_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___redArg(v_cache_328_, v_idx_329_);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___boxed(lean_object* v_00_u03b1_333_, lean_object* v_inst_334_, lean_object* v_inst_335_, lean_object* v_aig_336_, lean_object* v_cnf_337_, lean_object* v_cache_338_, lean_object* v_idx_339_, lean_object* v_h_340_, lean_object* v_htip_341_){
_start:
{
lean_object* v_res_342_; 
v_res_342_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse(v_00_u03b1_333_, v_inst_334_, v_inst_335_, v_aig_336_, v_cnf_337_, v_cache_338_, v_idx_339_, v_h_340_, v_htip_341_);
lean_dec(v_idx_339_);
lean_dec_ref(v_cnf_337_);
lean_dec_ref(v_aig_336_);
lean_dec_ref(v_inst_335_);
lean_dec_ref(v_inst_334_);
return v_res_342_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___redArg(lean_object* v_cache_343_, lean_object* v_idx_344_){
_start:
{
uint8_t v___x_345_; lean_object* v___x_346_; lean_object* v_out_347_; 
v___x_345_ = 1;
v___x_346_ = lean_box(v___x_345_);
v_out_347_ = lean_array_fset(v_cache_343_, v_idx_344_, v___x_346_);
return v_out_347_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___redArg___boxed(lean_object* v_cache_348_, lean_object* v_idx_349_){
_start:
{
lean_object* v_res_350_; 
v_res_350_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___redArg(v_cache_348_, v_idx_349_);
lean_dec(v_idx_349_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom(lean_object* v_00_u03b1_351_, lean_object* v_inst_352_, lean_object* v_inst_353_, lean_object* v_aig_354_, lean_object* v_cnf_355_, lean_object* v_a_356_, lean_object* v_cache_357_, lean_object* v_idx_358_, lean_object* v_h_359_, lean_object* v_htip_360_){
_start:
{
lean_object* v___x_361_; 
v___x_361_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___redArg(v_cache_357_, v_idx_358_);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___boxed(lean_object* v_00_u03b1_362_, lean_object* v_inst_363_, lean_object* v_inst_364_, lean_object* v_aig_365_, lean_object* v_cnf_366_, lean_object* v_a_367_, lean_object* v_cache_368_, lean_object* v_idx_369_, lean_object* v_h_370_, lean_object* v_htip_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom(v_00_u03b1_362_, v_inst_363_, v_inst_364_, v_aig_365_, v_cnf_366_, v_a_367_, v_cache_368_, v_idx_369_, v_h_370_, v_htip_371_);
lean_dec(v_idx_369_);
lean_dec(v_a_367_);
lean_dec_ref(v_cnf_366_);
lean_dec_ref(v_aig_365_);
lean_dec_ref(v_inst_364_);
lean_dec_ref(v_inst_363_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___redArg(lean_object* v_lhs_373_, lean_object* v_rhs_374_, lean_object* v_cache_375_, lean_object* v_idx_376_){
_start:
{
uint8_t v___x_377_; lean_object* v___x_378_; lean_object* v_out_379_; 
v___x_377_ = 1;
v___x_378_ = lean_box(v___x_377_);
v_out_379_ = lean_array_fset(v_cache_375_, v_idx_376_, v___x_378_);
return v_out_379_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___redArg___boxed(lean_object* v_lhs_380_, lean_object* v_rhs_381_, lean_object* v_cache_382_, lean_object* v_idx_383_){
_start:
{
lean_object* v_res_384_; 
v_res_384_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___redArg(v_lhs_380_, v_rhs_381_, v_cache_382_, v_idx_383_);
lean_dec(v_idx_383_);
lean_dec(v_rhs_381_);
lean_dec(v_lhs_380_);
return v_res_384_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate(lean_object* v_00_u03b1_385_, lean_object* v_inst_386_, lean_object* v_inst_387_, lean_object* v_aig_388_, lean_object* v_cnf_389_, lean_object* v_lhs_390_, lean_object* v_rhs_391_, lean_object* v_cache_392_, lean_object* v_hlb_393_, lean_object* v_hrb_394_, lean_object* v_idx_395_, lean_object* v_h_396_, lean_object* v_htip_397_, lean_object* v_hl_398_, lean_object* v_hr_399_){
_start:
{
lean_object* v___x_400_; 
v___x_400_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___redArg(v_lhs_390_, v_rhs_391_, v_cache_392_, v_idx_395_);
return v___x_400_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___boxed(lean_object* v_00_u03b1_401_, lean_object* v_inst_402_, lean_object* v_inst_403_, lean_object* v_aig_404_, lean_object* v_cnf_405_, lean_object* v_lhs_406_, lean_object* v_rhs_407_, lean_object* v_cache_408_, lean_object* v_hlb_409_, lean_object* v_hrb_410_, lean_object* v_idx_411_, lean_object* v_h_412_, lean_object* v_htip_413_, lean_object* v_hl_414_, lean_object* v_hr_415_){
_start:
{
lean_object* v_res_416_; 
v_res_416_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate(v_00_u03b1_401_, v_inst_402_, v_inst_403_, v_aig_404_, v_cnf_405_, v_lhs_406_, v_rhs_407_, v_cache_408_, v_hlb_409_, v_hrb_410_, v_idx_411_, v_h_412_, v_htip_413_, v_hl_414_, v_hr_415_);
lean_dec(v_idx_411_);
lean_dec(v_rhs_407_);
lean_dec(v_lhs_406_);
lean_dec_ref(v_cnf_405_);
lean_dec_ref(v_aig_404_);
lean_dec_ref(v_inst_403_);
lean_dec_ref(v_inst_402_);
return v_res_416_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___redArg(lean_object* v_cache_417_, lean_object* v_cond_418_, lean_object* v_ifTrue_419_, lean_object* v_ifFalse_420_, lean_object* v_idx_421_){
_start:
{
uint8_t v___x_422_; lean_object* v___x_423_; lean_object* v_out_424_; 
v___x_422_ = 1;
v___x_423_ = lean_box(v___x_422_);
v_out_424_ = lean_array_fset(v_cache_417_, v_idx_421_, v___x_423_);
return v_out_424_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___redArg___boxed(lean_object* v_cache_425_, lean_object* v_cond_426_, lean_object* v_ifTrue_427_, lean_object* v_ifFalse_428_, lean_object* v_idx_429_){
_start:
{
lean_object* v_res_430_; 
v_res_430_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___redArg(v_cache_425_, v_cond_426_, v_ifTrue_427_, v_ifFalse_428_, v_idx_429_);
lean_dec(v_idx_429_);
lean_dec(v_ifFalse_428_);
lean_dec(v_ifTrue_427_);
lean_dec(v_cond_426_);
return v_res_430_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte(lean_object* v_00_u03b1_431_, lean_object* v_inst_432_, lean_object* v_inst_433_, lean_object* v_aig_434_, lean_object* v_cnf_435_, lean_object* v_cache_436_, lean_object* v_cond_437_, lean_object* v_ifTrue_438_, lean_object* v_ifFalse_439_, lean_object* v_idx_440_, lean_object* v_hcb_441_, lean_object* v_htb_442_, lean_object* v_hfb_443_, lean_object* v_h_444_, lean_object* v_hltc_445_, lean_object* v_hltt_446_, lean_object* v_hltf_447_, lean_object* v_hc_448_, lean_object* v_ht_449_, lean_object* v_hf_450_, lean_object* v_hdenote_451_){
_start:
{
lean_object* v___x_452_; 
v___x_452_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___redArg(v_cache_436_, v_cond_437_, v_ifTrue_438_, v_ifFalse_439_, v_idx_440_);
return v___x_452_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___boxed(lean_object** _args){
lean_object* v_00_u03b1_453_ = _args[0];
lean_object* v_inst_454_ = _args[1];
lean_object* v_inst_455_ = _args[2];
lean_object* v_aig_456_ = _args[3];
lean_object* v_cnf_457_ = _args[4];
lean_object* v_cache_458_ = _args[5];
lean_object* v_cond_459_ = _args[6];
lean_object* v_ifTrue_460_ = _args[7];
lean_object* v_ifFalse_461_ = _args[8];
lean_object* v_idx_462_ = _args[9];
lean_object* v_hcb_463_ = _args[10];
lean_object* v_htb_464_ = _args[11];
lean_object* v_hfb_465_ = _args[12];
lean_object* v_h_466_ = _args[13];
lean_object* v_hltc_467_ = _args[14];
lean_object* v_hltt_468_ = _args[15];
lean_object* v_hltf_469_ = _args[16];
lean_object* v_hc_470_ = _args[17];
lean_object* v_ht_471_ = _args[18];
lean_object* v_hf_472_ = _args[19];
lean_object* v_hdenote_473_ = _args[20];
_start:
{
lean_object* v_res_474_; 
v_res_474_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte(v_00_u03b1_453_, v_inst_454_, v_inst_455_, v_aig_456_, v_cnf_457_, v_cache_458_, v_cond_459_, v_ifTrue_460_, v_ifFalse_461_, v_idx_462_, v_hcb_463_, v_htb_464_, v_hfb_465_, v_h_466_, v_hltc_467_, v_hltt_468_, v_hltf_469_, v_hc_470_, v_ht_471_, v_hf_472_, v_hdenote_473_);
lean_dec(v_idx_462_);
lean_dec(v_ifFalse_461_);
lean_dec(v_ifTrue_460_);
lean_dec(v_cond_459_);
lean_dec_ref(v_cnf_457_);
lean_dec_ref(v_aig_456_);
lean_dec_ref(v_inst_455_);
lean_dec_ref(v_inst_454_);
return v_res_474_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg(lean_object* v_aig_477_){
_start:
{
lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_478_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg___closed__0));
v___x_479_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_init___redArg(v_aig_477_);
v___x_480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_480_, 0, v___x_478_);
lean_ctor_set(v___x_480_, 1, v___x_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg___boxed(lean_object* v_aig_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg(v_aig_481_);
lean_dec_ref(v_aig_481_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty(lean_object* v_00_u03b1_483_, lean_object* v_inst_484_, lean_object* v_inst_485_, lean_object* v_aig_486_){
_start:
{
lean_object* v___x_487_; 
v___x_487_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg(v_aig_486_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_empty___boxed(lean_object* v_00_u03b1_488_, lean_object* v_inst_489_, lean_object* v_inst_490_, lean_object* v_aig_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l_Std_Internal_Sat_AIG_toCNF_State_empty(v_00_u03b1_488_, v_inst_489_, v_inst_490_, v_aig_491_);
lean_dec_ref(v_aig_491_);
lean_dec_ref(v_inst_490_);
lean_dec_ref(v_inst_489_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_cast___redArg(lean_object* v_aig2_493_, lean_object* v_state_494_){
_start:
{
lean_object* v_cnf_495_; lean_object* v_cache_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_504_; 
v_cnf_495_ = lean_ctor_get(v_state_494_, 0);
v_cache_496_ = lean_ctor_get(v_state_494_, 1);
v_isSharedCheck_504_ = !lean_is_exclusive(v_state_494_);
if (v_isSharedCheck_504_ == 0)
{
v___x_498_ = v_state_494_;
v_isShared_499_ = v_isSharedCheck_504_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_cache_496_);
lean_inc(v_cnf_495_);
lean_dec(v_state_494_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_504_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v___x_500_; lean_object* v___x_502_; 
v___x_500_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_cast___redArg(v_aig2_493_, v_cache_496_);
if (v_isShared_499_ == 0)
{
lean_ctor_set(v___x_498_, 1, v___x_500_);
v___x_502_ = v___x_498_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v_cnf_495_);
lean_ctor_set(v_reuseFailAlloc_503_, 1, v___x_500_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
return v___x_502_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_cast___redArg___boxed(lean_object* v_aig2_505_, lean_object* v_state_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l_Std_Internal_Sat_AIG_toCNF_State_cast___redArg(v_aig2_505_, v_state_506_);
lean_dec_ref(v_aig2_505_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_cast(lean_object* v_00_u03b1_508_, lean_object* v_inst_509_, lean_object* v_inst_510_, lean_object* v_aig1_511_, lean_object* v_aig2_512_, lean_object* v_state_513_, lean_object* v_hprefix_514_){
_start:
{
lean_object* v___x_515_; 
v___x_515_ = l_Std_Internal_Sat_AIG_toCNF_State_cast___redArg(v_aig2_512_, v_state_513_);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_State_cast___boxed(lean_object* v_00_u03b1_516_, lean_object* v_inst_517_, lean_object* v_inst_518_, lean_object* v_aig1_519_, lean_object* v_aig2_520_, lean_object* v_state_521_, lean_object* v_hprefix_522_){
_start:
{
lean_object* v_res_523_; 
v_res_523_ = l_Std_Internal_Sat_AIG_toCNF_State_cast(v_00_u03b1_516_, v_inst_517_, v_inst_518_, v_aig1_519_, v_aig2_520_, v_state_521_, v_hprefix_522_);
lean_dec_ref(v_aig2_520_);
lean_dec_ref(v_aig1_519_);
lean_dec_ref(v_inst_518_);
lean_dec_ref(v_inst_517_);
return v_res_523_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___redArg(lean_object* v_state_524_, lean_object* v_idx_525_){
_start:
{
lean_object* v_cnf_526_; lean_object* v_cache_527_; lean_object* v___x_529_; uint8_t v_isShared_530_; uint8_t v_isSharedCheck_537_; 
v_cnf_526_ = lean_ctor_get(v_state_524_, 0);
v_cache_527_ = lean_ctor_get(v_state_524_, 1);
v_isSharedCheck_537_ = !lean_is_exclusive(v_state_524_);
if (v_isSharedCheck_537_ == 0)
{
v___x_529_ = v_state_524_;
v_isShared_530_ = v_isSharedCheck_537_;
goto v_resetjp_528_;
}
else
{
lean_inc(v_cache_527_);
lean_inc(v_cnf_526_);
lean_dec(v_state_524_);
v___x_529_ = lean_box(0);
v_isShared_530_ = v_isSharedCheck_537_;
goto v_resetjp_528_;
}
v_resetjp_528_:
{
lean_object* v_val_531_; lean_object* v_newCnf_532_; lean_object* v___x_533_; lean_object* v___x_535_; 
v_val_531_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___redArg(v_cache_527_, v_idx_525_);
v_newCnf_532_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg(v_idx_525_);
v___x_533_ = l_Array_append___redArg(v_cnf_526_, v_newCnf_532_);
lean_dec_ref(v_newCnf_532_);
if (v_isShared_530_ == 0)
{
lean_ctor_set(v___x_529_, 1, v_val_531_);
lean_ctor_set(v___x_529_, 0, v___x_533_);
v___x_535_ = v___x_529_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v___x_533_);
lean_ctor_set(v_reuseFailAlloc_536_, 1, v_val_531_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse(lean_object* v_00_u03b1_538_, lean_object* v_inst_539_, lean_object* v_inst_540_, lean_object* v_aig_541_, lean_object* v_state_542_, lean_object* v_idx_543_, lean_object* v_h_544_, lean_object* v_htip_545_){
_start:
{
lean_object* v___x_546_; 
v___x_546_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___redArg(v_state_542_, v_idx_543_);
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___boxed(lean_object* v_00_u03b1_547_, lean_object* v_inst_548_, lean_object* v_inst_549_, lean_object* v_aig_550_, lean_object* v_state_551_, lean_object* v_idx_552_, lean_object* v_h_553_, lean_object* v_htip_554_){
_start:
{
lean_object* v_res_555_; 
v_res_555_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse(v_00_u03b1_547_, v_inst_548_, v_inst_549_, v_aig_550_, v_state_551_, v_idx_552_, v_h_553_, v_htip_554_);
lean_dec_ref(v_aig_550_);
lean_dec_ref(v_inst_549_);
lean_dec_ref(v_inst_548_);
return v_res_555_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___redArg(lean_object* v_state_556_, lean_object* v_idx_557_){
_start:
{
lean_object* v_cnf_558_; lean_object* v_cache_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_567_; 
v_cnf_558_ = lean_ctor_get(v_state_556_, 0);
v_cache_559_ = lean_ctor_get(v_state_556_, 1);
v_isSharedCheck_567_ = !lean_is_exclusive(v_state_556_);
if (v_isSharedCheck_567_ == 0)
{
v___x_561_ = v_state_556_;
v_isShared_562_ = v_isSharedCheck_567_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_cache_559_);
lean_inc(v_cnf_558_);
lean_dec(v_state_556_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_567_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v_val_563_; lean_object* v___x_565_; 
v_val_563_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___redArg(v_cache_559_, v_idx_557_);
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 1, v_val_563_);
v___x_565_ = v___x_561_;
goto v_reusejp_564_;
}
else
{
lean_object* v_reuseFailAlloc_566_; 
v_reuseFailAlloc_566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_566_, 0, v_cnf_558_);
lean_ctor_set(v_reuseFailAlloc_566_, 1, v_val_563_);
v___x_565_ = v_reuseFailAlloc_566_;
goto v_reusejp_564_;
}
v_reusejp_564_:
{
return v___x_565_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___redArg___boxed(lean_object* v_state_568_, lean_object* v_idx_569_){
_start:
{
lean_object* v_res_570_; 
v_res_570_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___redArg(v_state_568_, v_idx_569_);
lean_dec(v_idx_569_);
return v_res_570_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom(lean_object* v_00_u03b1_571_, lean_object* v_inst_572_, lean_object* v_inst_573_, lean_object* v_aig_574_, lean_object* v_a_575_, lean_object* v_state_576_, lean_object* v_idx_577_, lean_object* v_h_578_, lean_object* v_htip_579_){
_start:
{
lean_object* v___x_580_; 
v___x_580_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___redArg(v_state_576_, v_idx_577_);
return v___x_580_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___boxed(lean_object* v_00_u03b1_581_, lean_object* v_inst_582_, lean_object* v_inst_583_, lean_object* v_aig_584_, lean_object* v_a_585_, lean_object* v_state_586_, lean_object* v_idx_587_, lean_object* v_h_588_, lean_object* v_htip_589_){
_start:
{
lean_object* v_res_590_; 
v_res_590_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom(v_00_u03b1_581_, v_inst_582_, v_inst_583_, v_aig_584_, v_a_585_, v_state_586_, v_idx_587_, v_h_588_, v_htip_589_);
lean_dec(v_idx_587_);
lean_dec(v_a_585_);
lean_dec_ref(v_aig_584_);
lean_dec_ref(v_inst_583_);
lean_dec_ref(v_inst_582_);
return v_res_590_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___redArg(lean_object* v_lhs_591_, lean_object* v_rhs_592_, lean_object* v_state_593_, lean_object* v_idx_594_){
_start:
{
lean_object* v_cnf_595_; lean_object* v_cache_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_624_; 
v_cnf_595_ = lean_ctor_get(v_state_593_, 0);
v_cache_596_ = lean_ctor_get(v_state_593_, 1);
v_isSharedCheck_624_ = !lean_is_exclusive(v_state_593_);
if (v_isSharedCheck_624_ == 0)
{
v___x_598_ = v_state_593_;
v_isShared_599_ = v_isSharedCheck_624_;
goto v_resetjp_597_;
}
else
{
lean_inc(v_cache_596_);
lean_inc(v_cnf_595_);
lean_dec(v_state_593_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_624_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; uint8_t v___y_604_; uint8_t v___y_605_; uint8_t v___y_613_; lean_object* v___x_619_; lean_object* v___x_620_; uint8_t v___x_621_; 
v___x_600_ = lean_unsigned_to_nat(1u);
v___x_601_ = lean_nat_shiftr(v_lhs_591_, v___x_600_);
v___x_602_ = lean_nat_shiftr(v_rhs_592_, v___x_600_);
v___x_619_ = lean_nat_land(v___x_600_, v_lhs_591_);
v___x_620_ = lean_unsigned_to_nat(0u);
v___x_621_ = lean_nat_dec_eq(v___x_619_, v___x_620_);
lean_dec(v___x_619_);
if (v___x_621_ == 0)
{
uint8_t v___x_622_; 
v___x_622_ = 1;
v___y_613_ = v___x_622_;
goto v___jp_612_;
}
else
{
uint8_t v___x_623_; 
v___x_623_ = 0;
v___y_613_ = v___x_623_;
goto v___jp_612_;
}
v___jp_603_:
{
lean_object* v_val_606_; lean_object* v_newCnf_607_; lean_object* v___x_608_; lean_object* v___x_610_; 
v_val_606_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___redArg(v_lhs_591_, v_rhs_592_, v_cache_596_, v_idx_594_);
v_newCnf_607_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg(v_idx_594_, v___x_601_, v___x_602_, v___y_604_, v___y_605_);
v___x_608_ = l_Array_append___redArg(v_cnf_595_, v_newCnf_607_);
lean_dec_ref(v_newCnf_607_);
if (v_isShared_599_ == 0)
{
lean_ctor_set(v___x_598_, 1, v_val_606_);
lean_ctor_set(v___x_598_, 0, v___x_608_);
v___x_610_ = v___x_598_;
goto v_reusejp_609_;
}
else
{
lean_object* v_reuseFailAlloc_611_; 
v_reuseFailAlloc_611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_611_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_611_, 1, v_val_606_);
v___x_610_ = v_reuseFailAlloc_611_;
goto v_reusejp_609_;
}
v_reusejp_609_:
{
return v___x_610_;
}
}
v___jp_612_:
{
lean_object* v___x_614_; lean_object* v___x_615_; uint8_t v___x_616_; 
v___x_614_ = lean_nat_land(v___x_600_, v_rhs_592_);
v___x_615_ = lean_unsigned_to_nat(0u);
v___x_616_ = lean_nat_dec_eq(v___x_614_, v___x_615_);
lean_dec(v___x_614_);
if (v___x_616_ == 0)
{
uint8_t v___x_617_; 
v___x_617_ = 1;
v___y_604_ = v___y_613_;
v___y_605_ = v___x_617_;
goto v___jp_603_;
}
else
{
uint8_t v___x_618_; 
v___x_618_ = 0;
v___y_604_ = v___y_613_;
v___y_605_ = v___x_618_;
goto v___jp_603_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___redArg___boxed(lean_object* v_lhs_625_, lean_object* v_rhs_626_, lean_object* v_state_627_, lean_object* v_idx_628_){
_start:
{
lean_object* v_res_629_; 
v_res_629_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___redArg(v_lhs_625_, v_rhs_626_, v_state_627_, v_idx_628_);
lean_dec(v_rhs_626_);
lean_dec(v_lhs_625_);
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate(lean_object* v_00_u03b1_630_, lean_object* v_inst_631_, lean_object* v_inst_632_, lean_object* v_aig_633_, lean_object* v_lhs_634_, lean_object* v_rhs_635_, lean_object* v_state_636_, lean_object* v_hlb_637_, lean_object* v_hrb_638_, lean_object* v_idx_639_, lean_object* v_h_640_, lean_object* v_htip_641_, lean_object* v_hl_642_, lean_object* v_hr_643_){
_start:
{
lean_object* v___x_644_; 
v___x_644_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___redArg(v_lhs_634_, v_rhs_635_, v_state_636_, v_idx_639_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___boxed(lean_object* v_00_u03b1_645_, lean_object* v_inst_646_, lean_object* v_inst_647_, lean_object* v_aig_648_, lean_object* v_lhs_649_, lean_object* v_rhs_650_, lean_object* v_state_651_, lean_object* v_hlb_652_, lean_object* v_hrb_653_, lean_object* v_idx_654_, lean_object* v_h_655_, lean_object* v_htip_656_, lean_object* v_hl_657_, lean_object* v_hr_658_){
_start:
{
lean_object* v_res_659_; 
v_res_659_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate(v_00_u03b1_645_, v_inst_646_, v_inst_647_, v_aig_648_, v_lhs_649_, v_rhs_650_, v_state_651_, v_hlb_652_, v_hrb_653_, v_idx_654_, v_h_655_, v_htip_656_, v_hl_657_, v_hr_658_);
lean_dec(v_rhs_650_);
lean_dec(v_lhs_649_);
lean_dec_ref(v_aig_648_);
lean_dec_ref(v_inst_647_);
lean_dec_ref(v_inst_646_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___redArg(lean_object* v_state_660_, lean_object* v_cond_661_, lean_object* v_ifTrue_662_, lean_object* v_ifFalse_663_, lean_object* v_idx_664_){
_start:
{
lean_object* v_cnf_665_; lean_object* v_cache_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_704_; 
v_cnf_665_ = lean_ctor_get(v_state_660_, 0);
v_cache_666_ = lean_ctor_get(v_state_660_, 1);
v_isSharedCheck_704_ = !lean_is_exclusive(v_state_660_);
if (v_isSharedCheck_704_ == 0)
{
v___x_668_ = v_state_660_;
v_isShared_669_ = v_isSharedCheck_704_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_cache_666_);
lean_inc(v_cnf_665_);
lean_dec(v_state_660_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_704_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; uint8_t v___y_675_; uint8_t v___y_676_; uint8_t v___y_677_; uint8_t v___y_685_; uint8_t v___y_686_; uint8_t v___y_693_; lean_object* v___x_699_; lean_object* v___x_700_; uint8_t v___x_701_; 
v___x_670_ = lean_unsigned_to_nat(1u);
v___x_671_ = lean_nat_shiftr(v_cond_661_, v___x_670_);
v___x_672_ = lean_nat_shiftr(v_ifTrue_662_, v___x_670_);
v___x_673_ = lean_nat_shiftr(v_ifFalse_663_, v___x_670_);
v___x_699_ = lean_nat_land(v___x_670_, v_cond_661_);
v___x_700_ = lean_unsigned_to_nat(0u);
v___x_701_ = lean_nat_dec_eq(v___x_699_, v___x_700_);
lean_dec(v___x_699_);
if (v___x_701_ == 0)
{
uint8_t v___x_702_; 
v___x_702_ = 1;
v___y_693_ = v___x_702_;
goto v___jp_692_;
}
else
{
uint8_t v___x_703_; 
v___x_703_ = 0;
v___y_693_ = v___x_703_;
goto v___jp_692_;
}
v___jp_674_:
{
lean_object* v_val_678_; lean_object* v_newCnf_679_; lean_object* v___x_680_; lean_object* v___x_682_; 
v_val_678_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___redArg(v_cache_666_, v_cond_661_, v_ifTrue_662_, v_ifFalse_663_, v_idx_664_);
v_newCnf_679_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_iteToCNF___redArg(v_idx_664_, v___x_671_, v___x_672_, v___x_673_, v___y_676_, v___y_675_, v___y_677_);
v___x_680_ = l_Array_append___redArg(v_cnf_665_, v_newCnf_679_);
lean_dec_ref(v_newCnf_679_);
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 1, v_val_678_);
lean_ctor_set(v___x_668_, 0, v___x_680_);
v___x_682_ = v___x_668_;
goto v_reusejp_681_;
}
else
{
lean_object* v_reuseFailAlloc_683_; 
v_reuseFailAlloc_683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_683_, 0, v___x_680_);
lean_ctor_set(v_reuseFailAlloc_683_, 1, v_val_678_);
v___x_682_ = v_reuseFailAlloc_683_;
goto v_reusejp_681_;
}
v_reusejp_681_:
{
return v___x_682_;
}
}
v___jp_684_:
{
lean_object* v___x_687_; lean_object* v___x_688_; uint8_t v___x_689_; 
v___x_687_ = lean_nat_land(v___x_670_, v_ifFalse_663_);
v___x_688_ = lean_unsigned_to_nat(0u);
v___x_689_ = lean_nat_dec_eq(v___x_687_, v___x_688_);
lean_dec(v___x_687_);
if (v___x_689_ == 0)
{
uint8_t v___x_690_; 
v___x_690_ = 1;
v___y_675_ = v___y_686_;
v___y_676_ = v___y_685_;
v___y_677_ = v___x_690_;
goto v___jp_674_;
}
else
{
uint8_t v___x_691_; 
v___x_691_ = 0;
v___y_675_ = v___y_686_;
v___y_676_ = v___y_685_;
v___y_677_ = v___x_691_;
goto v___jp_674_;
}
}
v___jp_692_:
{
lean_object* v___x_694_; lean_object* v___x_695_; uint8_t v___x_696_; 
v___x_694_ = lean_nat_land(v___x_670_, v_ifTrue_662_);
v___x_695_ = lean_unsigned_to_nat(0u);
v___x_696_ = lean_nat_dec_eq(v___x_694_, v___x_695_);
lean_dec(v___x_694_);
if (v___x_696_ == 0)
{
uint8_t v___x_697_; 
v___x_697_ = 1;
v___y_685_ = v___y_693_;
v___y_686_ = v___x_697_;
goto v___jp_684_;
}
else
{
uint8_t v___x_698_; 
v___x_698_ = 0;
v___y_685_ = v___y_693_;
v___y_686_ = v___x_698_;
goto v___jp_684_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___redArg___boxed(lean_object* v_state_705_, lean_object* v_cond_706_, lean_object* v_ifTrue_707_, lean_object* v_ifFalse_708_, lean_object* v_idx_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___redArg(v_state_705_, v_cond_706_, v_ifTrue_707_, v_ifFalse_708_, v_idx_709_);
lean_dec(v_ifFalse_708_);
lean_dec(v_ifTrue_707_);
lean_dec(v_cond_706_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte(lean_object* v_00_u03b1_711_, lean_object* v_inst_712_, lean_object* v_inst_713_, lean_object* v_aig_714_, lean_object* v_state_715_, lean_object* v_cond_716_, lean_object* v_ifTrue_717_, lean_object* v_ifFalse_718_, lean_object* v_idx_719_, lean_object* v_hcb_720_, lean_object* v_htb_721_, lean_object* v_hfb_722_, lean_object* v_h_723_, lean_object* v_hltc_724_, lean_object* v_hltt_725_, lean_object* v_hltf_726_, lean_object* v_hc_727_, lean_object* v_ht_728_, lean_object* v_hf_729_, lean_object* v_hdenote_730_){
_start:
{
lean_object* v___x_731_; 
v___x_731_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___redArg(v_state_715_, v_cond_716_, v_ifTrue_717_, v_ifFalse_718_, v_idx_719_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___boxed(lean_object** _args){
lean_object* v_00_u03b1_732_ = _args[0];
lean_object* v_inst_733_ = _args[1];
lean_object* v_inst_734_ = _args[2];
lean_object* v_aig_735_ = _args[3];
lean_object* v_state_736_ = _args[4];
lean_object* v_cond_737_ = _args[5];
lean_object* v_ifTrue_738_ = _args[6];
lean_object* v_ifFalse_739_ = _args[7];
lean_object* v_idx_740_ = _args[8];
lean_object* v_hcb_741_ = _args[9];
lean_object* v_htb_742_ = _args[10];
lean_object* v_hfb_743_ = _args[11];
lean_object* v_h_744_ = _args[12];
lean_object* v_hltc_745_ = _args[13];
lean_object* v_hltt_746_ = _args[14];
lean_object* v_hltf_747_ = _args[15];
lean_object* v_hc_748_ = _args[16];
lean_object* v_ht_749_ = _args[17];
lean_object* v_hf_750_ = _args[18];
lean_object* v_hdenote_751_ = _args[19];
_start:
{
lean_object* v_res_752_; 
v_res_752_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte(v_00_u03b1_732_, v_inst_733_, v_inst_734_, v_aig_735_, v_state_736_, v_cond_737_, v_ifTrue_738_, v_ifFalse_739_, v_idx_740_, v_hcb_741_, v_htb_742_, v_hfb_743_, v_h_744_, v_hltc_745_, v_hltt_746_, v_hltf_747_, v_hc_748_, v_ht_749_, v_hf_750_, v_hdenote_751_);
lean_dec(v_ifFalse_739_);
lean_dec(v_ifTrue_738_);
lean_dec(v_cond_737_);
lean_dec_ref(v_aig_735_);
lean_dec_ref(v_inst_734_);
lean_dec_ref(v_inst_733_);
return v_res_752_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_eval___redArg(lean_object* v_assign_753_, lean_object* v_state_754_){
_start:
{
lean_object* v_cnf_755_; uint8_t v___x_756_; 
v_cnf_755_ = lean_ctor_get(v_state_754_, 0);
v___x_756_ = l_Std_Internal_Sat_CNF_eval___redArg(v_assign_753_, v_cnf_755_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_eval___redArg___boxed(lean_object* v_assign_757_, lean_object* v_state_758_){
_start:
{
uint8_t v_res_759_; lean_object* v_r_760_; 
v_res_759_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_eval___redArg(v_assign_757_, v_state_758_);
lean_dec_ref(v_state_758_);
v_r_760_ = lean_box(v_res_759_);
return v_r_760_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_eval(lean_object* v_00_u03b1_761_, lean_object* v_inst_762_, lean_object* v_inst_763_, lean_object* v_aig_764_, lean_object* v_assign_765_, lean_object* v_state_766_){
_start:
{
uint8_t v___x_767_; 
v___x_767_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_eval___redArg(v_assign_765_, v_state_766_);
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_eval___boxed(lean_object* v_00_u03b1_768_, lean_object* v_inst_769_, lean_object* v_inst_770_, lean_object* v_aig_771_, lean_object* v_assign_772_, lean_object* v_state_773_){
_start:
{
uint8_t v_res_774_; lean_object* v_r_775_; 
v_res_774_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_eval(v_00_u03b1_768_, v_inst_769_, v_inst_770_, v_aig_771_, v_assign_772_, v_state_773_);
lean_dec_ref(v_state_773_);
lean_dec_ref(v_aig_771_);
lean_dec_ref(v_inst_770_);
lean_dec_ref(v_inst_769_);
v_r_775_ = lean_box(v_res_774_);
return v_r_775_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_go___redArg(lean_object* v_l0_776_, lean_object* v_l1_777_, lean_object* v_r0_778_, lean_object* v_r1_779_){
_start:
{
lean_object* v___x_780_; lean_object* v___x_781_; uint8_t v___x_782_; 
v___x_780_ = lean_unsigned_to_nat(1u);
v___x_781_ = lean_nat_lxor(v_r0_778_, v___x_780_);
v___x_782_ = lean_nat_dec_eq(v_l0_776_, v___x_781_);
if (v___x_782_ == 0)
{
lean_object* v___x_783_; uint8_t v___x_784_; 
v___x_783_ = lean_nat_lxor(v_r1_779_, v___x_780_);
v___x_784_ = lean_nat_dec_eq(v_l0_776_, v___x_783_);
if (v___x_784_ == 0)
{
uint8_t v___x_785_; 
v___x_785_ = lean_nat_dec_eq(v_l1_777_, v___x_781_);
if (v___x_785_ == 0)
{
uint8_t v___x_786_; 
v___x_786_ = lean_nat_dec_eq(v_l1_777_, v___x_783_);
lean_dec(v___x_783_);
if (v___x_786_ == 0)
{
lean_object* v___x_787_; 
lean_dec(v___x_781_);
lean_dec(v_l1_777_);
lean_dec(v_l0_776_);
v___x_787_ = lean_box(0);
return v___x_787_;
}
else
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; 
v___x_788_ = lean_nat_lxor(v_l0_776_, v___x_780_);
lean_dec(v_l0_776_);
v___x_789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_789_, 0, v___x_788_);
lean_ctor_set(v___x_789_, 1, v___x_781_);
v___x_790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_790_, 0, v_l1_777_);
lean_ctor_set(v___x_790_, 1, v___x_789_);
v___x_791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_791_, 0, v___x_790_);
return v___x_791_;
}
}
else
{
lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
lean_dec(v___x_781_);
v___x_792_ = lean_nat_lxor(v_l0_776_, v___x_780_);
lean_dec(v_l0_776_);
v___x_793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_793_, 0, v___x_792_);
lean_ctor_set(v___x_793_, 1, v___x_783_);
v___x_794_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_794_, 0, v_l1_777_);
lean_ctor_set(v___x_794_, 1, v___x_793_);
v___x_795_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_795_, 0, v___x_794_);
return v___x_795_;
}
}
else
{
lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; 
lean_dec(v___x_783_);
v___x_796_ = lean_nat_lxor(v_l1_777_, v___x_780_);
lean_dec(v_l1_777_);
v___x_797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_797_, 0, v___x_796_);
lean_ctor_set(v___x_797_, 1, v___x_781_);
v___x_798_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_798_, 0, v_l0_776_);
lean_ctor_set(v___x_798_, 1, v___x_797_);
v___x_799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_799_, 0, v___x_798_);
return v___x_799_;
}
}
else
{
lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; 
lean_dec(v___x_781_);
v___x_800_ = lean_nat_lxor(v_l1_777_, v___x_780_);
lean_dec(v_l1_777_);
v___x_801_ = lean_nat_lxor(v_r1_779_, v___x_780_);
v___x_802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_802_, 0, v___x_800_);
lean_ctor_set(v___x_802_, 1, v___x_801_);
v___x_803_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_803_, 0, v_l0_776_);
lean_ctor_set(v___x_803_, 1, v___x_802_);
v___x_804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_804_, 0, v___x_803_);
return v___x_804_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_go___redArg___boxed(lean_object* v_l0_805_, lean_object* v_l1_806_, lean_object* v_r0_807_, lean_object* v_r1_808_){
_start:
{
lean_object* v_res_809_; 
v_res_809_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_go___redArg(v_l0_805_, v_l1_806_, v_r0_807_, v_r1_808_);
lean_dec(v_r1_808_);
lean_dec(v_r0_807_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_go(lean_object* v_l_810_, lean_object* v_r_811_, lean_object* v_l0_812_, lean_object* v_l1_813_, lean_object* v_r0_814_, lean_object* v_r1_815_){
_start:
{
lean_object* v___x_816_; 
v___x_816_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_go___redArg(v_l0_812_, v_l1_813_, v_r0_814_, v_r1_815_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_go___boxed(lean_object* v_l_817_, lean_object* v_r_818_, lean_object* v_l0_819_, lean_object* v_l1_820_, lean_object* v_r0_821_, lean_object* v_r1_822_){
_start:
{
lean_object* v_res_823_; 
v_res_823_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_go(v_l_817_, v_r_818_, v_l0_819_, v_l1_820_, v_r0_821_, v_r1_822_);
lean_dec(v_r1_822_);
lean_dec(v_r0_821_);
lean_dec(v_r_818_);
lean_dec(v_l_817_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___redArg(lean_object* v_aig_824_, lean_object* v_root_825_){
_start:
{
lean_object* v_decls_826_; lean_object* v___x_827_; 
v_decls_826_ = lean_ctor_get(v_aig_824_, 0);
v___x_827_ = lean_array_fget_borrowed(v_decls_826_, v_root_825_);
if (lean_obj_tag(v___x_827_) == 2)
{
lean_object* v_l_828_; lean_object* v_r_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; uint8_t v___x_833_; 
v_l_828_ = lean_ctor_get(v___x_827_, 0);
v_r_829_ = lean_ctor_get(v___x_827_, 1);
v___x_830_ = lean_unsigned_to_nat(1u);
v___x_831_ = lean_nat_land(v___x_830_, v_l_828_);
v___x_832_ = lean_unsigned_to_nat(0u);
v___x_833_ = lean_nat_dec_eq(v___x_831_, v___x_832_);
lean_dec(v___x_831_);
if (v___x_833_ == 0)
{
lean_object* v___x_834_; uint8_t v___x_835_; 
v___x_834_ = lean_nat_land(v___x_830_, v_r_829_);
v___x_835_ = lean_nat_dec_eq(v___x_834_, v___x_832_);
lean_dec(v___x_834_);
if (v___x_835_ == 0)
{
lean_object* v___x_836_; lean_object* v___x_837_; 
v___x_836_ = lean_nat_shiftr(v_l_828_, v___x_830_);
v___x_837_ = lean_array_fget_borrowed(v_decls_826_, v___x_836_);
lean_dec(v___x_836_);
if (lean_obj_tag(v___x_837_) == 2)
{
lean_object* v_l_838_; lean_object* v_r_839_; lean_object* v___x_840_; lean_object* v___x_841_; 
v_l_838_ = lean_ctor_get(v___x_837_, 0);
v_r_839_ = lean_ctor_get(v___x_837_, 1);
v___x_840_ = lean_nat_shiftr(v_r_829_, v___x_830_);
v___x_841_ = lean_array_fget_borrowed(v_decls_826_, v___x_840_);
lean_dec(v___x_840_);
if (lean_obj_tag(v___x_841_) == 2)
{
lean_object* v_l_842_; lean_object* v_r_843_; lean_object* v___x_844_; 
v_l_842_ = lean_ctor_get(v___x_841_, 0);
v_r_843_ = lean_ctor_get(v___x_841_, 1);
lean_inc(v_r_839_);
lean_inc(v_l_838_);
v___x_844_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_go___redArg(v_l_838_, v_r_839_, v_l_842_, v_r_843_);
return v___x_844_;
}
else
{
lean_object* v___x_845_; 
v___x_845_ = lean_box(0);
return v___x_845_;
}
}
else
{
lean_object* v___x_846_; 
v___x_846_ = lean_box(0);
return v___x_846_;
}
}
else
{
lean_object* v___x_847_; 
v___x_847_ = lean_box(0);
return v___x_847_;
}
}
else
{
lean_object* v___x_848_; 
v___x_848_ = lean_box(0);
return v___x_848_;
}
}
else
{
lean_object* v___x_849_; 
v___x_849_ = lean_box(0);
return v___x_849_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___redArg___boxed(lean_object* v_aig_850_, lean_object* v_root_851_){
_start:
{
lean_object* v_res_852_; 
v_res_852_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___redArg(v_aig_850_, v_root_851_);
lean_dec(v_root_851_);
lean_dec_ref(v_aig_850_);
return v_res_852_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte(lean_object* v_00_u03b1_853_, lean_object* v_inst_854_, lean_object* v_inst_855_, lean_object* v_aig_856_, lean_object* v_root_857_, lean_object* v_h_858_){
_start:
{
lean_object* v___x_859_; 
v___x_859_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___redArg(v_aig_856_, v_root_857_);
return v___x_859_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___boxed(lean_object* v_00_u03b1_860_, lean_object* v_inst_861_, lean_object* v_inst_862_, lean_object* v_aig_863_, lean_object* v_root_864_, lean_object* v_h_865_){
_start:
{
lean_object* v_res_866_; 
v_res_866_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte(v_00_u03b1_860_, v_inst_861_, v_inst_862_, v_aig_863_, v_root_864_, v_h_865_);
lean_dec(v_root_864_);
lean_dec_ref(v_aig_863_);
lean_dec_ref(v_inst_862_);
lean_dec_ref(v_inst_861_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(lean_object* v_aig_867_, lean_object* v_upper_868_, lean_object* v_state_869_){
_start:
{
lean_object* v_cache_870_; lean_object* v___x_871_; uint8_t v___x_872_; 
v_cache_870_ = lean_ctor_get(v_state_869_, 1);
v___x_871_ = lean_array_fget_borrowed(v_cache_870_, v_upper_868_);
v___x_872_ = lean_unbox(v___x_871_);
if (v___x_872_ == 0)
{
lean_object* v_decls_873_; lean_object* v_decl_874_; 
v_decls_873_ = lean_ctor_get(v_aig_867_, 0);
v_decl_874_ = lean_array_fget_borrowed(v_decls_873_, v_upper_868_);
switch(lean_obj_tag(v_decl_874_))
{
case 0:
{
lean_object* v___x_875_; 
v___x_875_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___redArg(v_state_869_, v_upper_868_);
return v___x_875_;
}
case 1:
{
lean_object* v___x_876_; 
v___x_876_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___redArg(v_state_869_, v_upper_868_);
lean_dec(v_upper_868_);
return v___x_876_;
}
case 2:
{
lean_object* v_l_877_; lean_object* v_r_878_; lean_object* v___x_879_; 
v_l_877_ = lean_ctor_get(v_decl_874_, 0);
v_r_878_ = lean_ctor_get(v_decl_874_, 1);
v___x_879_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___redArg(v_aig_867_, v_upper_868_);
if (!lean_is_scalar(v___x_879_))
{
lean_object* v_val_886_; lean_object* v_snd_887_; lean_object* v_fst_888_; lean_object* v_fst_889_; lean_object* v_snd_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v_val_893_; lean_object* v___x_894_; lean_object* v_val_895_; lean_object* v___x_896_; lean_object* v_val_897_; lean_object* v_val_898_; 
v_val_886_ = lean_ctor_get(v___x_879_, 0);
lean_inc(v_val_886_);
lean_dec_ref_known(v___x_879_, 1);
v_snd_887_ = lean_ctor_get(v_val_886_, 1);
lean_inc(v_snd_887_);
v_fst_888_ = lean_ctor_get(v_val_886_, 0);
lean_inc(v_fst_888_);
lean_dec(v_val_886_);
v_fst_889_ = lean_ctor_get(v_snd_887_, 0);
lean_inc(v_fst_889_);
v_snd_890_ = lean_ctor_get(v_snd_887_, 1);
lean_inc(v_snd_890_);
lean_dec(v_snd_887_);
v___x_891_ = lean_unsigned_to_nat(1u);
v___x_892_ = lean_nat_shiftr(v_fst_888_, v___x_891_);
v_val_893_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(v_aig_867_, v___x_892_, v_state_869_);
v___x_894_ = lean_nat_shiftr(v_fst_889_, v___x_891_);
v_val_895_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(v_aig_867_, v___x_894_, v_val_893_);
v___x_896_ = lean_nat_shiftr(v_snd_890_, v___x_891_);
v_val_897_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(v_aig_867_, v___x_896_, v_val_895_);
v_val_898_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___redArg(v_val_897_, v_fst_888_, v_fst_889_, v_snd_890_, v_upper_868_);
lean_dec(v_snd_890_);
lean_dec(v_fst_889_);
lean_dec(v_fst_888_);
return v_val_898_;
}
else
{
lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v_val_882_; lean_object* v___x_883_; lean_object* v_val_884_; lean_object* v_val_885_; 
v___x_880_ = lean_unsigned_to_nat(1u);
v___x_881_ = lean_nat_shiftr(v_l_877_, v___x_880_);
v_val_882_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(v_aig_867_, v___x_881_, v_state_869_);
v___x_883_ = lean_nat_shiftr(v_r_878_, v___x_880_);
v_val_884_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(v_aig_867_, v___x_883_, v_val_882_);
v_val_885_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___redArg(v_l_877_, v_r_878_, v_val_884_, v_upper_868_);
return v_val_885_;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_upper_868_);
return v_state_869_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg___boxed(lean_object* v_aig_899_, lean_object* v_upper_900_, lean_object* v_state_901_){
_start:
{
lean_object* v_res_902_; 
v_res_902_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(v_aig_899_, v_upper_900_, v_state_901_);
lean_dec_ref(v_aig_899_);
return v_res_902_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go(lean_object* v_00_u03b1_903_, lean_object* v_inst_904_, lean_object* v_inst_905_, lean_object* v_aig_906_, lean_object* v_upper_907_, lean_object* v_h_908_, lean_object* v_state_909_){
_start:
{
lean_object* v___x_910_; 
v___x_910_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(v_aig_906_, v_upper_907_, v_state_909_);
return v___x_910_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___boxed(lean_object* v_00_u03b1_911_, lean_object* v_inst_912_, lean_object* v_inst_913_, lean_object* v_aig_914_, lean_object* v_upper_915_, lean_object* v_h_916_, lean_object* v_state_917_){
_start:
{
lean_object* v_res_918_; 
v_res_918_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go(v_00_u03b1_911_, v_inst_912_, v_inst_913_, v_aig_914_, v_upper_915_, v_h_916_, v_state_917_);
lean_dec_ref(v_aig_914_);
lean_dec_ref(v_inst_913_);
lean_dec_ref(v_inst_912_);
return v_res_918_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___redArg(lean_object* v_cache_919_, lean_object* v_idx_920_){
_start:
{
uint8_t v___x_921_; lean_object* v___x_922_; lean_object* v_out_923_; 
v___x_921_ = 1;
v___x_922_ = lean_box(v___x_921_);
v_out_923_ = lean_array_fset(v_cache_919_, v_idx_920_, v___x_922_);
return v_out_923_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_cache_924_, lean_object* v_idx_925_){
_start:
{
lean_object* v_res_926_; 
v_res_926_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___redArg(v_cache_924_, v_idx_925_);
lean_dec(v_idx_925_);
return v_res_926_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___redArg(lean_object* v_inst_927_, lean_object* v_inst_928_, lean_object* v_aig_929_, lean_object* v_a_930_, lean_object* v_state_931_, lean_object* v_idx_932_){
_start:
{
lean_object* v_cnf_933_; lean_object* v_cache_934_; lean_object* v___x_936_; uint8_t v_isShared_937_; uint8_t v_isSharedCheck_942_; 
v_cnf_933_ = lean_ctor_get(v_state_931_, 0);
v_cache_934_ = lean_ctor_get(v_state_931_, 1);
v_isSharedCheck_942_ = !lean_is_exclusive(v_state_931_);
if (v_isSharedCheck_942_ == 0)
{
v___x_936_ = v_state_931_;
v_isShared_937_ = v_isSharedCheck_942_;
goto v_resetjp_935_;
}
else
{
lean_inc(v_cache_934_);
lean_inc(v_cnf_933_);
lean_dec(v_state_931_);
v___x_936_ = lean_box(0);
v_isShared_937_ = v_isSharedCheck_942_;
goto v_resetjp_935_;
}
v_resetjp_935_:
{
lean_object* v_val_938_; lean_object* v___x_940_; 
v_val_938_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___redArg(v_cache_934_, v_idx_932_);
if (v_isShared_937_ == 0)
{
lean_ctor_set(v___x_936_, 1, v_val_938_);
v___x_940_ = v___x_936_;
goto v_reusejp_939_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v_cnf_933_);
lean_ctor_set(v_reuseFailAlloc_941_, 1, v_val_938_);
v___x_940_ = v_reuseFailAlloc_941_;
goto v_reusejp_939_;
}
v_reusejp_939_:
{
return v___x_940_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___redArg___boxed(lean_object* v_inst_943_, lean_object* v_inst_944_, lean_object* v_aig_945_, lean_object* v_a_946_, lean_object* v_state_947_, lean_object* v_idx_948_){
_start:
{
lean_object* v_res_949_; 
v_res_949_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___redArg(v_inst_943_, v_inst_944_, v_aig_945_, v_a_946_, v_state_947_, v_idx_948_);
lean_dec(v_idx_948_);
lean_dec(v_a_946_);
lean_dec_ref(v_aig_945_);
lean_dec_ref(v_inst_944_);
lean_dec_ref(v_inst_943_);
return v_res_949_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___redArg(lean_object* v_aig_950_, lean_object* v_root_951_){
_start:
{
lean_object* v_decls_952_; lean_object* v___x_953_; 
v_decls_952_ = lean_ctor_get(v_aig_950_, 0);
v___x_953_ = lean_array_fget_borrowed(v_decls_952_, v_root_951_);
if (lean_obj_tag(v___x_953_) == 2)
{
lean_object* v_l_954_; lean_object* v_r_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; uint8_t v___x_959_; 
v_l_954_ = lean_ctor_get(v___x_953_, 0);
v_r_955_ = lean_ctor_get(v___x_953_, 1);
v___x_956_ = lean_unsigned_to_nat(1u);
v___x_957_ = lean_nat_land(v___x_956_, v_l_954_);
v___x_958_ = lean_unsigned_to_nat(0u);
v___x_959_ = lean_nat_dec_eq(v___x_957_, v___x_958_);
lean_dec(v___x_957_);
if (v___x_959_ == 0)
{
lean_object* v___x_960_; uint8_t v___x_961_; 
v___x_960_ = lean_nat_land(v___x_956_, v_r_955_);
v___x_961_ = lean_nat_dec_eq(v___x_960_, v___x_958_);
lean_dec(v___x_960_);
if (v___x_961_ == 0)
{
lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_962_ = lean_nat_shiftr(v_l_954_, v___x_956_);
v___x_963_ = lean_array_fget_borrowed(v_decls_952_, v___x_962_);
lean_dec(v___x_962_);
if (lean_obj_tag(v___x_963_) == 2)
{
lean_object* v_l_964_; lean_object* v_r_965_; lean_object* v___x_966_; lean_object* v___x_967_; 
v_l_964_ = lean_ctor_get(v___x_963_, 0);
v_r_965_ = lean_ctor_get(v___x_963_, 1);
v___x_966_ = lean_nat_shiftr(v_r_955_, v___x_956_);
v___x_967_ = lean_array_fget_borrowed(v_decls_952_, v___x_966_);
lean_dec(v___x_966_);
if (lean_obj_tag(v___x_967_) == 2)
{
lean_object* v_l_968_; lean_object* v_r_969_; lean_object* v___x_970_; 
v_l_968_ = lean_ctor_get(v___x_967_, 0);
v_r_969_ = lean_ctor_get(v___x_967_, 1);
lean_inc(v_r_965_);
lean_inc(v_l_964_);
v___x_970_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_go___redArg(v_l_964_, v_r_965_, v_l_968_, v_r_969_);
return v___x_970_;
}
else
{
lean_object* v___x_971_; 
v___x_971_ = lean_box(0);
return v___x_971_;
}
}
else
{
lean_object* v___x_972_; 
v___x_972_ = lean_box(0);
return v___x_972_;
}
}
else
{
lean_object* v___x_973_; 
v___x_973_ = lean_box(0);
return v___x_973_;
}
}
else
{
lean_object* v___x_974_; 
v___x_974_ = lean_box(0);
return v___x_974_;
}
}
else
{
lean_object* v___x_975_; 
v___x_975_ = lean_box(0);
return v___x_975_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___redArg___boxed(lean_object* v_aig_976_, lean_object* v_root_977_){
_start:
{
lean_object* v_res_978_; 
v_res_978_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___redArg(v_aig_976_, v_root_977_);
lean_dec(v_root_977_);
lean_dec_ref(v_aig_976_);
return v_res_978_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___redArg(lean_object* v_cache_979_, lean_object* v_idx_980_){
_start:
{
uint8_t v___x_981_; lean_object* v___x_982_; lean_object* v_out_983_; 
v___x_981_ = 1;
v___x_982_ = lean_box(v___x_981_);
v_out_983_ = lean_array_fset(v_cache_979_, v_idx_980_, v___x_982_);
return v_out_983_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_cache_984_, lean_object* v_idx_985_){
_start:
{
lean_object* v_res_986_; 
v_res_986_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___redArg(v_cache_984_, v_idx_985_);
lean_dec(v_idx_985_);
return v_res_986_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___redArg(lean_object* v_inst_987_, lean_object* v_inst_988_, lean_object* v_aig_989_, lean_object* v_state_990_, lean_object* v_idx_991_){
_start:
{
lean_object* v_cnf_992_; lean_object* v_cache_993_; lean_object* v___x_995_; uint8_t v_isShared_996_; uint8_t v_isSharedCheck_1003_; 
v_cnf_992_ = lean_ctor_get(v_state_990_, 0);
v_cache_993_ = lean_ctor_get(v_state_990_, 1);
v_isSharedCheck_1003_ = !lean_is_exclusive(v_state_990_);
if (v_isSharedCheck_1003_ == 0)
{
v___x_995_ = v_state_990_;
v_isShared_996_ = v_isSharedCheck_1003_;
goto v_resetjp_994_;
}
else
{
lean_inc(v_cache_993_);
lean_inc(v_cnf_992_);
lean_dec(v_state_990_);
v___x_995_ = lean_box(0);
v_isShared_996_ = v_isSharedCheck_1003_;
goto v_resetjp_994_;
}
v_resetjp_994_:
{
lean_object* v_val_997_; lean_object* v_newCnf_998_; lean_object* v___x_999_; lean_object* v___x_1001_; 
v_val_997_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___redArg(v_cache_993_, v_idx_991_);
v_newCnf_998_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg(v_idx_991_);
v___x_999_ = l_Array_append___redArg(v_cnf_992_, v_newCnf_998_);
lean_dec_ref(v_newCnf_998_);
if (v_isShared_996_ == 0)
{
lean_ctor_set(v___x_995_, 1, v_val_997_);
lean_ctor_set(v___x_995_, 0, v___x_999_);
v___x_1001_ = v___x_995_;
goto v_reusejp_1000_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v___x_999_);
lean_ctor_set(v_reuseFailAlloc_1002_, 1, v_val_997_);
v___x_1001_ = v_reuseFailAlloc_1002_;
goto v_reusejp_1000_;
}
v_reusejp_1000_:
{
return v___x_1001_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___redArg___boxed(lean_object* v_inst_1004_, lean_object* v_inst_1005_, lean_object* v_aig_1006_, lean_object* v_state_1007_, lean_object* v_idx_1008_){
_start:
{
lean_object* v_res_1009_; 
v_res_1009_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___redArg(v_inst_1004_, v_inst_1005_, v_aig_1006_, v_state_1007_, v_idx_1008_);
lean_dec_ref(v_aig_1006_);
lean_dec_ref(v_inst_1005_);
lean_dec_ref(v_inst_1004_);
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___redArg(lean_object* v_cache_1010_, lean_object* v_cond_1011_, lean_object* v_ifTrue_1012_, lean_object* v_ifFalse_1013_, lean_object* v_idx_1014_){
_start:
{
uint8_t v___x_1015_; lean_object* v___x_1016_; lean_object* v_out_1017_; 
v___x_1015_ = 1;
v___x_1016_ = lean_box(v___x_1015_);
v_out_1017_ = lean_array_fset(v_cache_1010_, v_idx_1014_, v___x_1016_);
return v_out_1017_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___redArg___boxed(lean_object* v_cache_1018_, lean_object* v_cond_1019_, lean_object* v_ifTrue_1020_, lean_object* v_ifFalse_1021_, lean_object* v_idx_1022_){
_start:
{
lean_object* v_res_1023_; 
v_res_1023_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___redArg(v_cache_1018_, v_cond_1019_, v_ifTrue_1020_, v_ifFalse_1021_, v_idx_1022_);
lean_dec(v_idx_1022_);
lean_dec(v_ifFalse_1021_);
lean_dec(v_ifTrue_1020_);
lean_dec(v_cond_1019_);
return v_res_1023_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___redArg(lean_object* v_inst_1024_, lean_object* v_inst_1025_, lean_object* v_aig_1026_, lean_object* v_state_1027_, lean_object* v_cond_1028_, lean_object* v_ifTrue_1029_, lean_object* v_ifFalse_1030_, lean_object* v_idx_1031_){
_start:
{
lean_object* v_cnf_1032_; lean_object* v_cache_1033_; lean_object* v___x_1035_; uint8_t v_isShared_1036_; uint8_t v_isSharedCheck_1071_; 
v_cnf_1032_ = lean_ctor_get(v_state_1027_, 0);
v_cache_1033_ = lean_ctor_get(v_state_1027_, 1);
v_isSharedCheck_1071_ = !lean_is_exclusive(v_state_1027_);
if (v_isSharedCheck_1071_ == 0)
{
v___x_1035_ = v_state_1027_;
v_isShared_1036_ = v_isSharedCheck_1071_;
goto v_resetjp_1034_;
}
else
{
lean_inc(v_cache_1033_);
lean_inc(v_cnf_1032_);
lean_dec(v_state_1027_);
v___x_1035_ = lean_box(0);
v_isShared_1036_ = v_isSharedCheck_1071_;
goto v_resetjp_1034_;
}
v_resetjp_1034_:
{
lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; uint8_t v___y_1042_; uint8_t v___y_1043_; uint8_t v___y_1044_; uint8_t v___y_1052_; uint8_t v___y_1053_; uint8_t v___y_1060_; lean_object* v___x_1066_; lean_object* v___x_1067_; uint8_t v___x_1068_; 
v___x_1037_ = lean_unsigned_to_nat(1u);
v___x_1038_ = lean_nat_shiftr(v_cond_1028_, v___x_1037_);
v___x_1039_ = lean_nat_shiftr(v_ifTrue_1029_, v___x_1037_);
v___x_1040_ = lean_nat_shiftr(v_ifFalse_1030_, v___x_1037_);
v___x_1066_ = lean_nat_land(v___x_1037_, v_cond_1028_);
v___x_1067_ = lean_unsigned_to_nat(0u);
v___x_1068_ = lean_nat_dec_eq(v___x_1066_, v___x_1067_);
lean_dec(v___x_1066_);
if (v___x_1068_ == 0)
{
uint8_t v___x_1069_; 
v___x_1069_ = 1;
v___y_1060_ = v___x_1069_;
goto v___jp_1059_;
}
else
{
uint8_t v___x_1070_; 
v___x_1070_ = 0;
v___y_1060_ = v___x_1070_;
goto v___jp_1059_;
}
v___jp_1041_:
{
lean_object* v_val_1045_; lean_object* v_newCnf_1046_; lean_object* v___x_1047_; lean_object* v___x_1049_; 
v_val_1045_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___redArg(v_cache_1033_, v_cond_1028_, v_ifTrue_1029_, v_ifFalse_1030_, v_idx_1031_);
v_newCnf_1046_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_iteToCNF___redArg(v_idx_1031_, v___x_1038_, v___x_1039_, v___x_1040_, v___y_1042_, v___y_1043_, v___y_1044_);
v___x_1047_ = l_Array_append___redArg(v_cnf_1032_, v_newCnf_1046_);
lean_dec_ref(v_newCnf_1046_);
if (v_isShared_1036_ == 0)
{
lean_ctor_set(v___x_1035_, 1, v_val_1045_);
lean_ctor_set(v___x_1035_, 0, v___x_1047_);
v___x_1049_ = v___x_1035_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v___x_1047_);
lean_ctor_set(v_reuseFailAlloc_1050_, 1, v_val_1045_);
v___x_1049_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
return v___x_1049_;
}
}
v___jp_1051_:
{
lean_object* v___x_1054_; lean_object* v___x_1055_; uint8_t v___x_1056_; 
v___x_1054_ = lean_nat_land(v___x_1037_, v_ifFalse_1030_);
v___x_1055_ = lean_unsigned_to_nat(0u);
v___x_1056_ = lean_nat_dec_eq(v___x_1054_, v___x_1055_);
lean_dec(v___x_1054_);
if (v___x_1056_ == 0)
{
uint8_t v___x_1057_; 
v___x_1057_ = 1;
v___y_1042_ = v___y_1052_;
v___y_1043_ = v___y_1053_;
v___y_1044_ = v___x_1057_;
goto v___jp_1041_;
}
else
{
uint8_t v___x_1058_; 
v___x_1058_ = 0;
v___y_1042_ = v___y_1052_;
v___y_1043_ = v___y_1053_;
v___y_1044_ = v___x_1058_;
goto v___jp_1041_;
}
}
v___jp_1059_:
{
lean_object* v___x_1061_; lean_object* v___x_1062_; uint8_t v___x_1063_; 
v___x_1061_ = lean_nat_land(v___x_1037_, v_ifTrue_1029_);
v___x_1062_ = lean_unsigned_to_nat(0u);
v___x_1063_ = lean_nat_dec_eq(v___x_1061_, v___x_1062_);
lean_dec(v___x_1061_);
if (v___x_1063_ == 0)
{
uint8_t v___x_1064_; 
v___x_1064_ = 1;
v___y_1052_ = v___y_1060_;
v___y_1053_ = v___x_1064_;
goto v___jp_1051_;
}
else
{
uint8_t v___x_1065_; 
v___x_1065_ = 0;
v___y_1052_ = v___y_1060_;
v___y_1053_ = v___x_1065_;
goto v___jp_1051_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___redArg___boxed(lean_object* v_inst_1072_, lean_object* v_inst_1073_, lean_object* v_aig_1074_, lean_object* v_state_1075_, lean_object* v_cond_1076_, lean_object* v_ifTrue_1077_, lean_object* v_ifFalse_1078_, lean_object* v_idx_1079_){
_start:
{
lean_object* v_res_1080_; 
v_res_1080_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___redArg(v_inst_1072_, v_inst_1073_, v_aig_1074_, v_state_1075_, v_cond_1076_, v_ifTrue_1077_, v_ifFalse_1078_, v_idx_1079_);
lean_dec(v_ifFalse_1078_);
lean_dec(v_ifTrue_1077_);
lean_dec(v_cond_1076_);
lean_dec_ref(v_aig_1074_);
lean_dec_ref(v_inst_1073_);
lean_dec_ref(v_inst_1072_);
return v_res_1080_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___redArg(lean_object* v_lhs_1081_, lean_object* v_rhs_1082_, lean_object* v_cache_1083_, lean_object* v_idx_1084_){
_start:
{
uint8_t v___x_1085_; lean_object* v___x_1086_; lean_object* v_out_1087_; 
v___x_1085_ = 1;
v___x_1086_ = lean_box(v___x_1085_);
v_out_1087_ = lean_array_fset(v_cache_1083_, v_idx_1084_, v___x_1086_);
return v_out_1087_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___redArg___boxed(lean_object* v_lhs_1088_, lean_object* v_rhs_1089_, lean_object* v_cache_1090_, lean_object* v_idx_1091_){
_start:
{
lean_object* v_res_1092_; 
v_res_1092_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___redArg(v_lhs_1088_, v_rhs_1089_, v_cache_1090_, v_idx_1091_);
lean_dec(v_idx_1091_);
lean_dec(v_rhs_1089_);
lean_dec(v_lhs_1088_);
return v_res_1092_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___redArg(lean_object* v_inst_1093_, lean_object* v_inst_1094_, lean_object* v_aig_1095_, lean_object* v_lhs_1096_, lean_object* v_rhs_1097_, lean_object* v_state_1098_, lean_object* v_idx_1099_){
_start:
{
lean_object* v_cnf_1100_; lean_object* v_cache_1101_; lean_object* v___x_1103_; uint8_t v_isShared_1104_; uint8_t v_isSharedCheck_1129_; 
v_cnf_1100_ = lean_ctor_get(v_state_1098_, 0);
v_cache_1101_ = lean_ctor_get(v_state_1098_, 1);
v_isSharedCheck_1129_ = !lean_is_exclusive(v_state_1098_);
if (v_isSharedCheck_1129_ == 0)
{
v___x_1103_ = v_state_1098_;
v_isShared_1104_ = v_isSharedCheck_1129_;
goto v_resetjp_1102_;
}
else
{
lean_inc(v_cache_1101_);
lean_inc(v_cnf_1100_);
lean_dec(v_state_1098_);
v___x_1103_ = lean_box(0);
v_isShared_1104_ = v_isSharedCheck_1129_;
goto v_resetjp_1102_;
}
v_resetjp_1102_:
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; uint8_t v___y_1109_; uint8_t v___y_1110_; uint8_t v___y_1118_; lean_object* v___x_1124_; lean_object* v___x_1125_; uint8_t v___x_1126_; 
v___x_1105_ = lean_unsigned_to_nat(1u);
v___x_1106_ = lean_nat_shiftr(v_lhs_1096_, v___x_1105_);
v___x_1107_ = lean_nat_shiftr(v_rhs_1097_, v___x_1105_);
v___x_1124_ = lean_nat_land(v___x_1105_, v_lhs_1096_);
v___x_1125_ = lean_unsigned_to_nat(0u);
v___x_1126_ = lean_nat_dec_eq(v___x_1124_, v___x_1125_);
lean_dec(v___x_1124_);
if (v___x_1126_ == 0)
{
uint8_t v___x_1127_; 
v___x_1127_ = 1;
v___y_1118_ = v___x_1127_;
goto v___jp_1117_;
}
else
{
uint8_t v___x_1128_; 
v___x_1128_ = 0;
v___y_1118_ = v___x_1128_;
goto v___jp_1117_;
}
v___jp_1108_:
{
lean_object* v_val_1111_; lean_object* v_newCnf_1112_; lean_object* v___x_1113_; lean_object* v___x_1115_; 
v_val_1111_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___redArg(v_lhs_1096_, v_rhs_1097_, v_cache_1101_, v_idx_1099_);
v_newCnf_1112_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg(v_idx_1099_, v___x_1106_, v___x_1107_, v___y_1109_, v___y_1110_);
v___x_1113_ = l_Array_append___redArg(v_cnf_1100_, v_newCnf_1112_);
lean_dec_ref(v_newCnf_1112_);
if (v_isShared_1104_ == 0)
{
lean_ctor_set(v___x_1103_, 1, v_val_1111_);
lean_ctor_set(v___x_1103_, 0, v___x_1113_);
v___x_1115_ = v___x_1103_;
goto v_reusejp_1114_;
}
else
{
lean_object* v_reuseFailAlloc_1116_; 
v_reuseFailAlloc_1116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1116_, 0, v___x_1113_);
lean_ctor_set(v_reuseFailAlloc_1116_, 1, v_val_1111_);
v___x_1115_ = v_reuseFailAlloc_1116_;
goto v_reusejp_1114_;
}
v_reusejp_1114_:
{
return v___x_1115_;
}
}
v___jp_1117_:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; uint8_t v___x_1121_; 
v___x_1119_ = lean_nat_land(v___x_1105_, v_rhs_1097_);
v___x_1120_ = lean_unsigned_to_nat(0u);
v___x_1121_ = lean_nat_dec_eq(v___x_1119_, v___x_1120_);
lean_dec(v___x_1119_);
if (v___x_1121_ == 0)
{
uint8_t v___x_1122_; 
v___x_1122_ = 1;
v___y_1109_ = v___y_1118_;
v___y_1110_ = v___x_1122_;
goto v___jp_1108_;
}
else
{
uint8_t v___x_1123_; 
v___x_1123_ = 0;
v___y_1109_ = v___y_1118_;
v___y_1110_ = v___x_1123_;
goto v___jp_1108_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___redArg___boxed(lean_object* v_inst_1130_, lean_object* v_inst_1131_, lean_object* v_aig_1132_, lean_object* v_lhs_1133_, lean_object* v_rhs_1134_, lean_object* v_state_1135_, lean_object* v_idx_1136_){
_start:
{
lean_object* v_res_1137_; 
v_res_1137_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___redArg(v_inst_1130_, v_inst_1131_, v_aig_1132_, v_lhs_1133_, v_rhs_1134_, v_state_1135_, v_idx_1136_);
lean_dec(v_rhs_1134_);
lean_dec(v_lhs_1133_);
lean_dec_ref(v_aig_1132_);
lean_dec_ref(v_inst_1131_);
lean_dec_ref(v_inst_1130_);
return v_res_1137_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(lean_object* v_inst_1138_, lean_object* v_inst_1139_, lean_object* v_aig_1140_, lean_object* v_upper_1141_, lean_object* v_state_1142_){
_start:
{
lean_object* v_cache_1143_; lean_object* v___x_1144_; uint8_t v___x_1145_; 
v_cache_1143_ = lean_ctor_get(v_state_1142_, 1);
v___x_1144_ = lean_array_fget_borrowed(v_cache_1143_, v_upper_1141_);
v___x_1145_ = lean_unbox(v___x_1144_);
if (v___x_1145_ == 0)
{
lean_object* v_decls_1146_; lean_object* v_decl_1147_; 
v_decls_1146_ = lean_ctor_get(v_aig_1140_, 0);
v_decl_1147_ = lean_array_fget_borrowed(v_decls_1146_, v_upper_1141_);
switch(lean_obj_tag(v_decl_1147_))
{
case 0:
{
lean_object* v___x_1148_; 
v___x_1148_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___redArg(v_inst_1138_, v_inst_1139_, v_aig_1140_, v_state_1142_, v_upper_1141_);
return v___x_1148_;
}
case 1:
{
lean_object* v_idx_1149_; lean_object* v___x_1150_; 
v_idx_1149_ = lean_ctor_get(v_decl_1147_, 0);
v___x_1150_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___redArg(v_inst_1138_, v_inst_1139_, v_aig_1140_, v_idx_1149_, v_state_1142_, v_upper_1141_);
lean_dec(v_upper_1141_);
return v___x_1150_;
}
case 2:
{
lean_object* v_l_1151_; lean_object* v_r_1152_; lean_object* v___x_1153_; 
v_l_1151_ = lean_ctor_get(v_decl_1147_, 0);
v_r_1152_ = lean_ctor_get(v_decl_1147_, 1);
v___x_1153_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___redArg(v_aig_1140_, v_upper_1141_);
if (!lean_is_scalar(v___x_1153_))
{
lean_object* v_val_1160_; lean_object* v_snd_1161_; lean_object* v_fst_1162_; lean_object* v_fst_1163_; lean_object* v_snd_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v_val_1167_; lean_object* v___x_1168_; lean_object* v_val_1169_; lean_object* v___x_1170_; lean_object* v_val_1171_; lean_object* v___x_1172_; 
v_val_1160_ = lean_ctor_get(v___x_1153_, 0);
lean_inc(v_val_1160_);
lean_dec_ref_known(v___x_1153_, 1);
v_snd_1161_ = lean_ctor_get(v_val_1160_, 1);
lean_inc(v_snd_1161_);
v_fst_1162_ = lean_ctor_get(v_val_1160_, 0);
lean_inc(v_fst_1162_);
lean_dec(v_val_1160_);
v_fst_1163_ = lean_ctor_get(v_snd_1161_, 0);
lean_inc(v_fst_1163_);
v_snd_1164_ = lean_ctor_get(v_snd_1161_, 1);
lean_inc(v_snd_1164_);
lean_dec(v_snd_1161_);
v___x_1165_ = lean_unsigned_to_nat(1u);
v___x_1166_ = lean_nat_shiftr(v_fst_1162_, v___x_1165_);
v_val_1167_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1138_, v_inst_1139_, v_aig_1140_, v___x_1166_, v_state_1142_);
v___x_1168_ = lean_nat_shiftr(v_fst_1163_, v___x_1165_);
v_val_1169_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1138_, v_inst_1139_, v_aig_1140_, v___x_1168_, v_val_1167_);
v___x_1170_ = lean_nat_shiftr(v_snd_1164_, v___x_1165_);
v_val_1171_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1138_, v_inst_1139_, v_aig_1140_, v___x_1170_, v_val_1169_);
v___x_1172_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___redArg(v_inst_1138_, v_inst_1139_, v_aig_1140_, v_val_1171_, v_fst_1162_, v_fst_1163_, v_snd_1164_, v_upper_1141_);
lean_dec(v_snd_1164_);
lean_dec(v_fst_1163_);
lean_dec(v_fst_1162_);
return v___x_1172_;
}
else
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v_val_1156_; lean_object* v___x_1157_; lean_object* v_val_1158_; lean_object* v___x_1159_; 
v___x_1154_ = lean_unsigned_to_nat(1u);
v___x_1155_ = lean_nat_shiftr(v_l_1151_, v___x_1154_);
v_val_1156_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1138_, v_inst_1139_, v_aig_1140_, v___x_1155_, v_state_1142_);
v___x_1157_ = lean_nat_shiftr(v_r_1152_, v___x_1154_);
v_val_1158_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1138_, v_inst_1139_, v_aig_1140_, v___x_1157_, v_val_1156_);
v___x_1159_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___redArg(v_inst_1138_, v_inst_1139_, v_aig_1140_, v_l_1151_, v_r_1152_, v_val_1158_, v_upper_1141_);
return v___x_1159_;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_upper_1141_);
return v_state_1142_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg___boxed(lean_object* v_inst_1173_, lean_object* v_inst_1174_, lean_object* v_aig_1175_, lean_object* v_upper_1176_, lean_object* v_state_1177_){
_start:
{
lean_object* v_res_1178_; 
v_res_1178_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1173_, v_inst_1174_, v_aig_1175_, v_upper_1176_, v_state_1177_);
lean_dec_ref(v_aig_1175_);
lean_dec_ref(v_inst_1174_);
lean_dec_ref(v_inst_1173_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_x27___redArg(lean_object* v_inst_1179_, lean_object* v_inst_1180_, lean_object* v_entry_1181_, lean_object* v_state_1182_){
_start:
{
lean_object* v_ref_1183_; lean_object* v_aig_1184_; lean_object* v_gate_1185_; lean_object* v___x_1186_; 
v_ref_1183_ = lean_ctor_get(v_entry_1181_, 1);
lean_inc_ref(v_ref_1183_);
v_aig_1184_ = lean_ctor_get(v_entry_1181_, 0);
lean_inc_ref(v_aig_1184_);
lean_dec_ref(v_entry_1181_);
v_gate_1185_ = lean_ctor_get(v_ref_1183_, 0);
lean_inc(v_gate_1185_);
lean_dec_ref(v_ref_1183_);
v___x_1186_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1179_, v_inst_1180_, v_aig_1184_, v_gate_1185_, v_state_1182_);
lean_dec_ref(v_aig_1184_);
return v___x_1186_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_x27___redArg___boxed(lean_object* v_inst_1187_, lean_object* v_inst_1188_, lean_object* v_entry_1189_, lean_object* v_state_1190_){
_start:
{
lean_object* v_res_1191_; 
v_res_1191_ = l_Std_Internal_Sat_AIG_toCNF_x27___redArg(v_inst_1187_, v_inst_1188_, v_entry_1189_, v_state_1190_);
lean_dec_ref(v_inst_1188_);
lean_dec_ref(v_inst_1187_);
return v_res_1191_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_x27(lean_object* v_00_u03b1_1192_, lean_object* v_inst_1193_, lean_object* v_inst_1194_, lean_object* v_entry_1195_, lean_object* v_state_1196_){
_start:
{
lean_object* v___x_1197_; 
v___x_1197_ = l_Std_Internal_Sat_AIG_toCNF_x27___redArg(v_inst_1193_, v_inst_1194_, v_entry_1195_, v_state_1196_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_x27___boxed(lean_object* v_00_u03b1_1198_, lean_object* v_inst_1199_, lean_object* v_inst_1200_, lean_object* v_entry_1201_, lean_object* v_state_1202_){
_start:
{
lean_object* v_res_1203_; 
v_res_1203_ = l_Std_Internal_Sat_AIG_toCNF_x27(v_00_u03b1_1198_, v_inst_1199_, v_inst_1200_, v_entry_1201_, v_state_1202_);
lean_dec_ref(v_inst_1200_);
lean_dec_ref(v_inst_1199_);
return v_res_1203_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2(lean_object* v_00_u03b1_1204_, lean_object* v_inst_1205_, lean_object* v_inst_1206_, lean_object* v_aig_1207_, lean_object* v_root_1208_, lean_object* v_h_1209_){
_start:
{
lean_object* v___x_1210_; 
v___x_1210_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___redArg(v_aig_1207_, v_root_1208_);
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___boxed(lean_object* v_00_u03b1_1211_, lean_object* v_inst_1212_, lean_object* v_inst_1213_, lean_object* v_aig_1214_, lean_object* v_root_1215_, lean_object* v_h_1216_){
_start:
{
lean_object* v_res_1217_; 
v_res_1217_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2(v_00_u03b1_1211_, v_inst_1212_, v_inst_1213_, v_aig_1214_, v_root_1215_, v_h_1216_);
lean_dec(v_root_1215_);
lean_dec_ref(v_aig_1214_);
lean_dec_ref(v_inst_1213_);
lean_dec_ref(v_inst_1212_);
return v_res_1217_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0(lean_object* v_00_u03b1_1218_, lean_object* v_inst_1219_, lean_object* v_inst_1220_, lean_object* v_aig_1221_, lean_object* v_upper_1222_, lean_object* v_h_1223_, lean_object* v_state_1224_){
_start:
{
lean_object* v___x_1225_; 
v___x_1225_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1219_, v_inst_1220_, v_aig_1221_, v_upper_1222_, v_state_1224_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___boxed(lean_object* v_00_u03b1_1226_, lean_object* v_inst_1227_, lean_object* v_inst_1228_, lean_object* v_aig_1229_, lean_object* v_upper_1230_, lean_object* v_h_1231_, lean_object* v_state_1232_){
_start:
{
lean_object* v_res_1233_; 
v_res_1233_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0(v_00_u03b1_1226_, v_inst_1227_, v_inst_1228_, v_aig_1229_, v_upper_1230_, v_h_1231_, v_state_1232_);
lean_dec_ref(v_aig_1229_);
lean_dec_ref(v_inst_1228_);
lean_dec_ref(v_inst_1227_);
return v_res_1233_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1234_, lean_object* v_inst_1235_, lean_object* v_inst_1236_, lean_object* v_aig_1237_, lean_object* v_cnf_1238_, lean_object* v_cache_1239_, lean_object* v_idx_1240_, lean_object* v_h_1241_, lean_object* v_htip_1242_){
_start:
{
lean_object* v___x_1243_; 
v___x_1243_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___redArg(v_cache_1239_, v_idx_1240_);
return v___x_1243_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1244_, lean_object* v_inst_1245_, lean_object* v_inst_1246_, lean_object* v_aig_1247_, lean_object* v_cnf_1248_, lean_object* v_cache_1249_, lean_object* v_idx_1250_, lean_object* v_h_1251_, lean_object* v_htip_1252_){
_start:
{
lean_object* v_res_1253_; 
v_res_1253_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1(v_00_u03b1_1244_, v_inst_1245_, v_inst_1246_, v_aig_1247_, v_cnf_1248_, v_cache_1249_, v_idx_1250_, v_h_1251_, v_htip_1252_);
lean_dec(v_idx_1250_);
lean_dec_ref(v_cnf_1248_);
lean_dec_ref(v_aig_1247_);
lean_dec_ref(v_inst_1246_);
lean_dec_ref(v_inst_1245_);
return v_res_1253_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0(lean_object* v_00_u03b1_1254_, lean_object* v_inst_1255_, lean_object* v_inst_1256_, lean_object* v_aig_1257_, lean_object* v_state_1258_, lean_object* v_idx_1259_, lean_object* v_h_1260_, lean_object* v_htip_1261_){
_start:
{
lean_object* v___x_1262_; 
v___x_1262_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___redArg(v_inst_1255_, v_inst_1256_, v_aig_1257_, v_state_1258_, v_idx_1259_);
return v___x_1262_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1263_, lean_object* v_inst_1264_, lean_object* v_inst_1265_, lean_object* v_aig_1266_, lean_object* v_state_1267_, lean_object* v_idx_1268_, lean_object* v_h_1269_, lean_object* v_htip_1270_){
_start:
{
lean_object* v_res_1271_; 
v_res_1271_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0(v_00_u03b1_1263_, v_inst_1264_, v_inst_1265_, v_aig_1266_, v_state_1267_, v_idx_1268_, v_h_1269_, v_htip_1270_);
lean_dec_ref(v_aig_1266_);
lean_dec_ref(v_inst_1265_);
lean_dec_ref(v_inst_1264_);
return v_res_1271_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_1272_, lean_object* v_inst_1273_, lean_object* v_inst_1274_, lean_object* v_aig_1275_, lean_object* v_cnf_1276_, lean_object* v_a_1277_, lean_object* v_cache_1278_, lean_object* v_idx_1279_, lean_object* v_h_1280_, lean_object* v_htip_1281_){
_start:
{
lean_object* v___x_1282_; 
v___x_1282_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___redArg(v_cache_1278_, v_idx_1279_);
return v___x_1282_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_1283_, lean_object* v_inst_1284_, lean_object* v_inst_1285_, lean_object* v_aig_1286_, lean_object* v_cnf_1287_, lean_object* v_a_1288_, lean_object* v_cache_1289_, lean_object* v_idx_1290_, lean_object* v_h_1291_, lean_object* v_htip_1292_){
_start:
{
lean_object* v_res_1293_; 
v_res_1293_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3(v_00_u03b1_1283_, v_inst_1284_, v_inst_1285_, v_aig_1286_, v_cnf_1287_, v_a_1288_, v_cache_1289_, v_idx_1290_, v_h_1291_, v_htip_1292_);
lean_dec(v_idx_1290_);
lean_dec(v_a_1288_);
lean_dec_ref(v_cnf_1287_);
lean_dec_ref(v_aig_1286_);
lean_dec_ref(v_inst_1285_);
lean_dec_ref(v_inst_1284_);
return v_res_1293_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1(lean_object* v_00_u03b1_1294_, lean_object* v_inst_1295_, lean_object* v_inst_1296_, lean_object* v_aig_1297_, lean_object* v_a_1298_, lean_object* v_state_1299_, lean_object* v_idx_1300_, lean_object* v_h_1301_, lean_object* v_htip_1302_){
_start:
{
lean_object* v___x_1303_; 
v___x_1303_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___redArg(v_inst_1295_, v_inst_1296_, v_aig_1297_, v_a_1298_, v_state_1299_, v_idx_1300_);
return v___x_1303_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1304_, lean_object* v_inst_1305_, lean_object* v_inst_1306_, lean_object* v_aig_1307_, lean_object* v_a_1308_, lean_object* v_state_1309_, lean_object* v_idx_1310_, lean_object* v_h_1311_, lean_object* v_htip_1312_){
_start:
{
lean_object* v_res_1313_; 
v_res_1313_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1(v_00_u03b1_1304_, v_inst_1305_, v_inst_1306_, v_aig_1307_, v_a_1308_, v_state_1309_, v_idx_1310_, v_h_1311_, v_htip_1312_);
lean_dec(v_idx_1310_);
lean_dec(v_a_1308_);
lean_dec_ref(v_aig_1307_);
lean_dec_ref(v_inst_1306_);
lean_dec_ref(v_inst_1305_);
return v_res_1313_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6(lean_object* v_00_u03b1_1314_, lean_object* v_inst_1315_, lean_object* v_inst_1316_, lean_object* v_aig_1317_, lean_object* v_cnf_1318_, lean_object* v_lhs_1319_, lean_object* v_rhs_1320_, lean_object* v_cache_1321_, lean_object* v_hlb_1322_, lean_object* v_hrb_1323_, lean_object* v_idx_1324_, lean_object* v_h_1325_, lean_object* v_htip_1326_, lean_object* v_hl_1327_, lean_object* v_hr_1328_){
_start:
{
lean_object* v___x_1329_; 
v___x_1329_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___redArg(v_lhs_1319_, v_rhs_1320_, v_cache_1321_, v_idx_1324_);
return v___x_1329_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___boxed(lean_object* v_00_u03b1_1330_, lean_object* v_inst_1331_, lean_object* v_inst_1332_, lean_object* v_aig_1333_, lean_object* v_cnf_1334_, lean_object* v_lhs_1335_, lean_object* v_rhs_1336_, lean_object* v_cache_1337_, lean_object* v_hlb_1338_, lean_object* v_hrb_1339_, lean_object* v_idx_1340_, lean_object* v_h_1341_, lean_object* v_htip_1342_, lean_object* v_hl_1343_, lean_object* v_hr_1344_){
_start:
{
lean_object* v_res_1345_; 
v_res_1345_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6(v_00_u03b1_1330_, v_inst_1331_, v_inst_1332_, v_aig_1333_, v_cnf_1334_, v_lhs_1335_, v_rhs_1336_, v_cache_1337_, v_hlb_1338_, v_hrb_1339_, v_idx_1340_, v_h_1341_, v_htip_1342_, v_hl_1343_, v_hr_1344_);
lean_dec(v_idx_1340_);
lean_dec(v_rhs_1336_);
lean_dec(v_lhs_1335_);
lean_dec_ref(v_cnf_1334_);
lean_dec_ref(v_aig_1333_);
lean_dec_ref(v_inst_1332_);
lean_dec_ref(v_inst_1331_);
return v_res_1345_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3(lean_object* v_00_u03b1_1346_, lean_object* v_inst_1347_, lean_object* v_inst_1348_, lean_object* v_aig_1349_, lean_object* v_lhs_1350_, lean_object* v_rhs_1351_, lean_object* v_state_1352_, lean_object* v_hlb_1353_, lean_object* v_hrb_1354_, lean_object* v_idx_1355_, lean_object* v_h_1356_, lean_object* v_htip_1357_, lean_object* v_hl_1358_, lean_object* v_hr_1359_){
_start:
{
lean_object* v___x_1360_; 
v___x_1360_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___redArg(v_inst_1347_, v_inst_1348_, v_aig_1349_, v_lhs_1350_, v_rhs_1351_, v_state_1352_, v_idx_1355_);
return v___x_1360_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___boxed(lean_object* v_00_u03b1_1361_, lean_object* v_inst_1362_, lean_object* v_inst_1363_, lean_object* v_aig_1364_, lean_object* v_lhs_1365_, lean_object* v_rhs_1366_, lean_object* v_state_1367_, lean_object* v_hlb_1368_, lean_object* v_hrb_1369_, lean_object* v_idx_1370_, lean_object* v_h_1371_, lean_object* v_htip_1372_, lean_object* v_hl_1373_, lean_object* v_hr_1374_){
_start:
{
lean_object* v_res_1375_; 
v_res_1375_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3(v_00_u03b1_1361_, v_inst_1362_, v_inst_1363_, v_aig_1364_, v_lhs_1365_, v_rhs_1366_, v_state_1367_, v_hlb_1368_, v_hrb_1369_, v_idx_1370_, v_h_1371_, v_htip_1372_, v_hl_1373_, v_hr_1374_);
lean_dec(v_rhs_1366_);
lean_dec(v_lhs_1365_);
lean_dec_ref(v_aig_1364_);
lean_dec_ref(v_inst_1363_);
lean_dec_ref(v_inst_1362_);
return v_res_1375_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8(lean_object* v_00_u03b1_1376_, lean_object* v_inst_1377_, lean_object* v_inst_1378_, lean_object* v_aig_1379_, lean_object* v_cnf_1380_, lean_object* v_cache_1381_, lean_object* v_cond_1382_, lean_object* v_ifTrue_1383_, lean_object* v_ifFalse_1384_, lean_object* v_idx_1385_, lean_object* v_hcb_1386_, lean_object* v_htb_1387_, lean_object* v_hfb_1388_, lean_object* v_h_1389_, lean_object* v_hltc_1390_, lean_object* v_hltt_1391_, lean_object* v_hltf_1392_, lean_object* v_hc_1393_, lean_object* v_ht_1394_, lean_object* v_hf_1395_, lean_object* v_hdenote_1396_){
_start:
{
lean_object* v___x_1397_; 
v___x_1397_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___redArg(v_cache_1381_, v_cond_1382_, v_ifTrue_1383_, v_ifFalse_1384_, v_idx_1385_);
return v___x_1397_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___boxed(lean_object** _args){
lean_object* v_00_u03b1_1398_ = _args[0];
lean_object* v_inst_1399_ = _args[1];
lean_object* v_inst_1400_ = _args[2];
lean_object* v_aig_1401_ = _args[3];
lean_object* v_cnf_1402_ = _args[4];
lean_object* v_cache_1403_ = _args[5];
lean_object* v_cond_1404_ = _args[6];
lean_object* v_ifTrue_1405_ = _args[7];
lean_object* v_ifFalse_1406_ = _args[8];
lean_object* v_idx_1407_ = _args[9];
lean_object* v_hcb_1408_ = _args[10];
lean_object* v_htb_1409_ = _args[11];
lean_object* v_hfb_1410_ = _args[12];
lean_object* v_h_1411_ = _args[13];
lean_object* v_hltc_1412_ = _args[14];
lean_object* v_hltt_1413_ = _args[15];
lean_object* v_hltf_1414_ = _args[16];
lean_object* v_hc_1415_ = _args[17];
lean_object* v_ht_1416_ = _args[18];
lean_object* v_hf_1417_ = _args[19];
lean_object* v_hdenote_1418_ = _args[20];
_start:
{
lean_object* v_res_1419_; 
v_res_1419_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8(v_00_u03b1_1398_, v_inst_1399_, v_inst_1400_, v_aig_1401_, v_cnf_1402_, v_cache_1403_, v_cond_1404_, v_ifTrue_1405_, v_ifFalse_1406_, v_idx_1407_, v_hcb_1408_, v_htb_1409_, v_hfb_1410_, v_h_1411_, v_hltc_1412_, v_hltt_1413_, v_hltf_1414_, v_hc_1415_, v_ht_1416_, v_hf_1417_, v_hdenote_1418_);
lean_dec(v_idx_1407_);
lean_dec(v_ifFalse_1406_);
lean_dec(v_ifTrue_1405_);
lean_dec(v_cond_1404_);
lean_dec_ref(v_cnf_1402_);
lean_dec_ref(v_aig_1401_);
lean_dec_ref(v_inst_1400_);
lean_dec_ref(v_inst_1399_);
return v_res_1419_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4(lean_object* v_00_u03b1_1420_, lean_object* v_inst_1421_, lean_object* v_inst_1422_, lean_object* v_aig_1423_, lean_object* v_state_1424_, lean_object* v_cond_1425_, lean_object* v_ifTrue_1426_, lean_object* v_ifFalse_1427_, lean_object* v_idx_1428_, lean_object* v_hcb_1429_, lean_object* v_htb_1430_, lean_object* v_hfb_1431_, lean_object* v_h_1432_, lean_object* v_hltc_1433_, lean_object* v_hltt_1434_, lean_object* v_hltf_1435_, lean_object* v_hc_1436_, lean_object* v_ht_1437_, lean_object* v_hf_1438_, lean_object* v_hdenote_1439_){
_start:
{
lean_object* v___x_1440_; 
v___x_1440_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___redArg(v_inst_1421_, v_inst_1422_, v_aig_1423_, v_state_1424_, v_cond_1425_, v_ifTrue_1426_, v_ifFalse_1427_, v_idx_1428_);
return v___x_1440_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___boxed(lean_object** _args){
lean_object* v_00_u03b1_1441_ = _args[0];
lean_object* v_inst_1442_ = _args[1];
lean_object* v_inst_1443_ = _args[2];
lean_object* v_aig_1444_ = _args[3];
lean_object* v_state_1445_ = _args[4];
lean_object* v_cond_1446_ = _args[5];
lean_object* v_ifTrue_1447_ = _args[6];
lean_object* v_ifFalse_1448_ = _args[7];
lean_object* v_idx_1449_ = _args[8];
lean_object* v_hcb_1450_ = _args[9];
lean_object* v_htb_1451_ = _args[10];
lean_object* v_hfb_1452_ = _args[11];
lean_object* v_h_1453_ = _args[12];
lean_object* v_hltc_1454_ = _args[13];
lean_object* v_hltt_1455_ = _args[14];
lean_object* v_hltf_1456_ = _args[15];
lean_object* v_hc_1457_ = _args[16];
lean_object* v_ht_1458_ = _args[17];
lean_object* v_hf_1459_ = _args[18];
lean_object* v_hdenote_1460_ = _args[19];
_start:
{
lean_object* v_res_1461_; 
v_res_1461_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4(v_00_u03b1_1441_, v_inst_1442_, v_inst_1443_, v_aig_1444_, v_state_1445_, v_cond_1446_, v_ifTrue_1447_, v_ifFalse_1448_, v_idx_1449_, v_hcb_1450_, v_htb_1451_, v_hfb_1452_, v_h_1453_, v_hltc_1454_, v_hltt_1455_, v_hltf_1456_, v_hc_1457_, v_ht_1458_, v_hf_1459_, v_hdenote_1460_);
lean_dec(v_ifFalse_1448_);
lean_dec(v_ifTrue_1447_);
lean_dec(v_cond_1446_);
lean_dec_ref(v_aig_1444_);
lean_dec_ref(v_inst_1443_);
lean_dec_ref(v_inst_1442_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF___redArg(lean_object* v_inst_1464_, lean_object* v_inst_1465_, lean_object* v_entry_1466_){
_start:
{
lean_object* v_aig_1467_; lean_object* v_ref_1468_; lean_object* v___x_1469_; lean_object* v_state_1470_; lean_object* v_cnf_1471_; lean_object* v___x_1473_; uint8_t v_isShared_1474_; uint8_t v_isSharedCheck_1491_; 
v_aig_1467_ = lean_ctor_get(v_entry_1466_, 0);
v_ref_1468_ = lean_ctor_get(v_entry_1466_, 1);
lean_inc_ref(v_ref_1468_);
v___x_1469_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg(v_aig_1467_);
v_state_1470_ = l_Std_Internal_Sat_AIG_toCNF_x27___redArg(v_inst_1464_, v_inst_1465_, v_entry_1466_, v___x_1469_);
v_cnf_1471_ = lean_ctor_get(v_state_1470_, 0);
v_isSharedCheck_1491_ = !lean_is_exclusive(v_state_1470_);
if (v_isSharedCheck_1491_ == 0)
{
lean_object* v_unused_1492_; 
v_unused_1492_ = lean_ctor_get(v_state_1470_, 1);
lean_dec(v_unused_1492_);
v___x_1473_ = v_state_1470_;
v_isShared_1474_ = v_isSharedCheck_1491_;
goto v_resetjp_1472_;
}
else
{
lean_inc(v_cnf_1471_);
lean_dec(v_state_1470_);
v___x_1473_ = lean_box(0);
v_isShared_1474_ = v_isSharedCheck_1491_;
goto v_resetjp_1472_;
}
v_resetjp_1472_:
{
lean_object* v_gate_1475_; uint8_t v_invert_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___y_1480_; uint8_t v___y_1481_; 
v_gate_1475_ = lean_ctor_get(v_ref_1468_, 0);
lean_inc(v_gate_1475_);
v_invert_1476_ = lean_ctor_get_uint8(v_ref_1468_, sizeof(void*)*1);
lean_dec_ref(v_ref_1468_);
v___x_1477_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toCNF___redArg___closed__0));
v___x_1478_ = l_ByteArray_empty;
if (v_invert_1476_ == 0)
{
lean_object* v___x_1487_; uint8_t v___x_1488_; 
v___x_1487_ = lean_array_push(v___x_1477_, v_gate_1475_);
v___x_1488_ = 1;
v___y_1480_ = v___x_1487_;
v___y_1481_ = v___x_1488_;
goto v___jp_1479_;
}
else
{
lean_object* v___x_1489_; uint8_t v___x_1490_; 
v___x_1489_ = lean_array_push(v___x_1477_, v_gate_1475_);
v___x_1490_ = 0;
v___y_1480_ = v___x_1489_;
v___y_1481_ = v___x_1490_;
goto v___jp_1479_;
}
v___jp_1479_:
{
lean_object* v___x_1482_; lean_object* v___x_1484_; 
v___x_1482_ = lean_byte_array_push(v___x_1478_, v___y_1481_);
if (v_isShared_1474_ == 0)
{
lean_ctor_set(v___x_1473_, 1, v___x_1482_);
lean_ctor_set(v___x_1473_, 0, v___y_1480_);
v___x_1484_ = v___x_1473_;
goto v_reusejp_1483_;
}
else
{
lean_object* v_reuseFailAlloc_1486_; 
v_reuseFailAlloc_1486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1486_, 0, v___y_1480_);
lean_ctor_set(v_reuseFailAlloc_1486_, 1, v___x_1482_);
v___x_1484_ = v_reuseFailAlloc_1486_;
goto v_reusejp_1483_;
}
v_reusejp_1483_:
{
lean_object* v___x_1485_; 
v___x_1485_ = lean_array_push(v_cnf_1471_, v___x_1484_);
return v___x_1485_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF___redArg___boxed(lean_object* v_inst_1493_, lean_object* v_inst_1494_, lean_object* v_entry_1495_){
_start:
{
lean_object* v_res_1496_; 
v_res_1496_ = l_Std_Internal_Sat_AIG_toCNF___redArg(v_inst_1493_, v_inst_1494_, v_entry_1495_);
lean_dec_ref(v_inst_1494_);
lean_dec_ref(v_inst_1493_);
return v_res_1496_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF(lean_object* v_00_u03b1_1497_, lean_object* v_inst_1498_, lean_object* v_inst_1499_, lean_object* v_entry_1500_){
_start:
{
lean_object* v_aig_1501_; lean_object* v_ref_1502_; lean_object* v___x_1503_; lean_object* v_state_1504_; lean_object* v_cnf_1505_; lean_object* v___x_1507_; uint8_t v_isShared_1508_; uint8_t v_isSharedCheck_1525_; 
v_aig_1501_ = lean_ctor_get(v_entry_1500_, 0);
v_ref_1502_ = lean_ctor_get(v_entry_1500_, 1);
lean_inc_ref(v_ref_1502_);
v___x_1503_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg(v_aig_1501_);
v_state_1504_ = l_Std_Internal_Sat_AIG_toCNF_x27___redArg(v_inst_1498_, v_inst_1499_, v_entry_1500_, v___x_1503_);
v_cnf_1505_ = lean_ctor_get(v_state_1504_, 0);
v_isSharedCheck_1525_ = !lean_is_exclusive(v_state_1504_);
if (v_isSharedCheck_1525_ == 0)
{
lean_object* v_unused_1526_; 
v_unused_1526_ = lean_ctor_get(v_state_1504_, 1);
lean_dec(v_unused_1526_);
v___x_1507_ = v_state_1504_;
v_isShared_1508_ = v_isSharedCheck_1525_;
goto v_resetjp_1506_;
}
else
{
lean_inc(v_cnf_1505_);
lean_dec(v_state_1504_);
v___x_1507_ = lean_box(0);
v_isShared_1508_ = v_isSharedCheck_1525_;
goto v_resetjp_1506_;
}
v_resetjp_1506_:
{
lean_object* v_gate_1509_; uint8_t v_invert_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___y_1514_; uint8_t v___y_1515_; 
v_gate_1509_ = lean_ctor_get(v_ref_1502_, 0);
lean_inc(v_gate_1509_);
v_invert_1510_ = lean_ctor_get_uint8(v_ref_1502_, sizeof(void*)*1);
lean_dec_ref(v_ref_1502_);
v___x_1511_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toCNF___redArg___closed__0));
v___x_1512_ = l_ByteArray_empty;
if (v_invert_1510_ == 0)
{
lean_object* v___x_1521_; uint8_t v___x_1522_; 
v___x_1521_ = lean_array_push(v___x_1511_, v_gate_1509_);
v___x_1522_ = 1;
v___y_1514_ = v___x_1521_;
v___y_1515_ = v___x_1522_;
goto v___jp_1513_;
}
else
{
lean_object* v___x_1523_; uint8_t v___x_1524_; 
v___x_1523_ = lean_array_push(v___x_1511_, v_gate_1509_);
v___x_1524_ = 0;
v___y_1514_ = v___x_1523_;
v___y_1515_ = v___x_1524_;
goto v___jp_1513_;
}
v___jp_1513_:
{
lean_object* v___x_1516_; lean_object* v___x_1518_; 
v___x_1516_ = lean_byte_array_push(v___x_1512_, v___y_1515_);
if (v_isShared_1508_ == 0)
{
lean_ctor_set(v___x_1507_, 1, v___x_1516_);
lean_ctor_set(v___x_1507_, 0, v___y_1514_);
v___x_1518_ = v___x_1507_;
goto v_reusejp_1517_;
}
else
{
lean_object* v_reuseFailAlloc_1520_; 
v_reuseFailAlloc_1520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1520_, 0, v___y_1514_);
lean_ctor_set(v_reuseFailAlloc_1520_, 1, v___x_1516_);
v___x_1518_ = v_reuseFailAlloc_1520_;
goto v_reusejp_1517_;
}
v_reusejp_1517_:
{
lean_object* v___x_1519_; 
v___x_1519_ = lean_array_push(v_cnf_1505_, v___x_1518_);
return v___x_1519_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF___boxed(lean_object* v_00_u03b1_1527_, lean_object* v_inst_1528_, lean_object* v_inst_1529_, lean_object* v_entry_1530_){
_start:
{
lean_object* v_res_1531_; 
v_res_1531_ = l_Std_Internal_Sat_AIG_toCNF(v_00_u03b1_1527_, v_inst_1528_, v_inst_1529_, v_entry_1530_);
lean_dec_ref(v_inst_1529_);
lean_dec_ref(v_inst_1528_);
return v_res_1531_;
}
}
lean_object* runtime_initialize_Std_Internal_Sat_CNF(uint8_t builtin);
lean_object* runtime_initialize_Std_Internal_Sat_AIG_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Internal_Sat_AIG_CNF(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Internal_Sat_CNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Sat_AIG_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Internal_Sat_AIG_CNF(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Internal_Sat_CNF(uint8_t builtin);
lean_object* initialize_Std_Internal_Sat_AIG_Lemmas(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Internal_Sat_AIG_CNF(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Internal_Sat_CNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Internal_Sat_AIG_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Sat_AIG_CNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Internal_Sat_AIG_CNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Internal_Sat_AIG_CNF(builtin);
}
#ifdef __cplusplus
}
#endif
