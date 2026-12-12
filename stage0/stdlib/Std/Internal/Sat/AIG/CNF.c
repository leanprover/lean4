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
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_match__4_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_match__4_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go_match__103_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go_match__103_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go_match__81_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go_match__81_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_209_) == 0)
{
uint8_t v___x_210_; 
lean_dec_ref(v_assign_202_);
v___x_210_ = 0;
return v___x_210_;
}
else
{
lean_object* v_val_211_; lean_object* v___x_212_; uint8_t v___x_213_; 
v_val_211_ = lean_ctor_get(v___x_209_, 0);
lean_inc(v_val_211_);
lean_dec_ref_known(v___x_209_, 1);
v___x_212_ = lean_apply_1(v_assign_202_, v_val_211_);
v___x_213_ = lean_unbox(v___x_212_);
return v___x_213_;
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
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_match__4_splitter___redArg(lean_object* v_x_867_, lean_object* v_h__1_868_, lean_object* v_h__2_869_){
_start:
{
if (lean_obj_tag(v_x_867_) == 2)
{
lean_object* v_l_870_; lean_object* v_r_871_; lean_object* v___x_872_; 
lean_dec(v_h__2_869_);
v_l_870_ = lean_ctor_get(v_x_867_, 0);
lean_inc(v_l_870_);
v_r_871_ = lean_ctor_get(v_x_867_, 1);
lean_inc(v_r_871_);
lean_dec_ref_known(v_x_867_, 2);
v___x_872_ = lean_apply_3(v_h__1_868_, v_l_870_, v_r_871_, lean_box(0));
return v___x_872_;
}
else
{
lean_object* v___x_873_; 
lean_dec(v_h__1_868_);
v___x_873_ = lean_apply_3(v_h__2_869_, v_x_867_, lean_box(0), lean_box(0));
return v___x_873_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_match__4_splitter(lean_object* v_00_u03b1_874_, lean_object* v_motive_875_, lean_object* v_x_876_, lean_object* v_h__1_877_, lean_object* v_h__2_878_){
_start:
{
if (lean_obj_tag(v_x_876_) == 2)
{
lean_object* v_l_879_; lean_object* v_r_880_; lean_object* v___x_881_; 
lean_dec(v_h__2_878_);
v_l_879_ = lean_ctor_get(v_x_876_, 0);
lean_inc(v_l_879_);
v_r_880_ = lean_ctor_get(v_x_876_, 1);
lean_inc(v_r_880_);
lean_dec_ref_known(v_x_876_, 2);
v___x_881_ = lean_apply_3(v_h__1_877_, v_l_879_, v_r_880_, lean_box(0));
return v___x_881_;
}
else
{
lean_object* v___x_882_; 
lean_dec(v_h__1_877_);
v___x_882_ = lean_apply_3(v_h__2_878_, v_x_876_, lean_box(0), lean_box(0));
return v___x_882_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_match__1_splitter___redArg(lean_object* v_x_883_, lean_object* v_x_884_, lean_object* v_h__1_885_, lean_object* v_h__2_886_){
_start:
{
if (lean_obj_tag(v_x_883_) == 2)
{
if (lean_obj_tag(v_x_884_) == 2)
{
lean_object* v_l_887_; lean_object* v_r_888_; lean_object* v_l_889_; lean_object* v_r_890_; lean_object* v___x_891_; 
lean_dec(v_h__2_886_);
v_l_887_ = lean_ctor_get(v_x_883_, 0);
lean_inc(v_l_887_);
v_r_888_ = lean_ctor_get(v_x_883_, 1);
lean_inc(v_r_888_);
lean_dec_ref_known(v_x_883_, 2);
v_l_889_ = lean_ctor_get(v_x_884_, 0);
lean_inc(v_l_889_);
v_r_890_ = lean_ctor_get(v_x_884_, 1);
lean_inc(v_r_890_);
lean_dec_ref_known(v_x_884_, 2);
v___x_891_ = lean_apply_6(v_h__1_885_, v_l_887_, v_r_888_, v_l_889_, v_r_890_, lean_box(0), lean_box(0));
return v___x_891_;
}
else
{
lean_object* v___x_892_; 
lean_dec(v_h__1_885_);
v___x_892_ = lean_apply_5(v_h__2_886_, v_x_883_, v_x_884_, lean_box(0), lean_box(0), lean_box(0));
return v___x_892_;
}
}
else
{
lean_object* v___x_893_; 
lean_dec(v_h__1_885_);
v___x_893_ = lean_apply_5(v_h__2_886_, v_x_883_, v_x_884_, lean_box(0), lean_box(0), lean_box(0));
return v___x_893_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_match__1_splitter(lean_object* v_00_u03b1_894_, lean_object* v_motive_895_, lean_object* v_x_896_, lean_object* v_x_897_, lean_object* v_h__1_898_, lean_object* v_h__2_899_){
_start:
{
if (lean_obj_tag(v_x_896_) == 2)
{
if (lean_obj_tag(v_x_897_) == 2)
{
lean_object* v_l_900_; lean_object* v_r_901_; lean_object* v_l_902_; lean_object* v_r_903_; lean_object* v___x_904_; 
lean_dec(v_h__2_899_);
v_l_900_ = lean_ctor_get(v_x_896_, 0);
lean_inc(v_l_900_);
v_r_901_ = lean_ctor_get(v_x_896_, 1);
lean_inc(v_r_901_);
lean_dec_ref_known(v_x_896_, 2);
v_l_902_ = lean_ctor_get(v_x_897_, 0);
lean_inc(v_l_902_);
v_r_903_ = lean_ctor_get(v_x_897_, 1);
lean_inc(v_r_903_);
lean_dec_ref_known(v_x_897_, 2);
v___x_904_ = lean_apply_6(v_h__1_898_, v_l_900_, v_r_901_, v_l_902_, v_r_903_, lean_box(0), lean_box(0));
return v___x_904_;
}
else
{
lean_object* v___x_905_; 
lean_dec(v_h__1_898_);
v___x_905_ = lean_apply_5(v_h__2_899_, v_x_896_, v_x_897_, lean_box(0), lean_box(0), lean_box(0));
return v___x_905_;
}
}
else
{
lean_object* v___x_906_; 
lean_dec(v_h__1_898_);
v___x_906_ = lean_apply_5(v_h__2_899_, v_x_896_, v_x_897_, lean_box(0), lean_box(0), lean_box(0));
return v___x_906_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(lean_object* v_aig_907_, lean_object* v_upper_908_, lean_object* v_state_909_){
_start:
{
lean_object* v_cache_910_; lean_object* v___x_911_; uint8_t v___x_912_; 
v_cache_910_ = lean_ctor_get(v_state_909_, 1);
v___x_911_ = lean_array_fget_borrowed(v_cache_910_, v_upper_908_);
v___x_912_ = lean_unbox(v___x_911_);
if (v___x_912_ == 0)
{
lean_object* v_decls_913_; lean_object* v_decl_914_; 
v_decls_913_ = lean_ctor_get(v_aig_907_, 0);
v_decl_914_ = lean_array_fget_borrowed(v_decls_913_, v_upper_908_);
switch(lean_obj_tag(v_decl_914_))
{
case 0:
{
lean_object* v___x_915_; 
v___x_915_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___redArg(v_state_909_, v_upper_908_);
return v___x_915_;
}
case 1:
{
lean_object* v___x_916_; 
v___x_916_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___redArg(v_state_909_, v_upper_908_);
lean_dec(v_upper_908_);
return v___x_916_;
}
default: 
{
lean_object* v_l_917_; lean_object* v_r_918_; lean_object* v___x_919_; 
v_l_917_ = lean_ctor_get(v_decl_914_, 0);
v_r_918_ = lean_ctor_get(v_decl_914_, 1);
v___x_919_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___redArg(v_aig_907_, v_upper_908_);
if (lean_obj_tag(v___x_919_) == 0)
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v_val_922_; lean_object* v___x_923_; lean_object* v_val_924_; lean_object* v_val_925_; 
v___x_920_ = lean_unsigned_to_nat(1u);
v___x_921_ = lean_nat_shiftr(v_l_917_, v___x_920_);
v_val_922_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(v_aig_907_, v___x_921_, v_state_909_);
v___x_923_ = lean_nat_shiftr(v_r_918_, v___x_920_);
v_val_924_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(v_aig_907_, v___x_923_, v_val_922_);
v_val_925_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___redArg(v_l_917_, v_r_918_, v_val_924_, v_upper_908_);
return v_val_925_;
}
else
{
lean_object* v_val_926_; lean_object* v_snd_927_; lean_object* v_fst_928_; lean_object* v_fst_929_; lean_object* v_snd_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v_val_933_; lean_object* v___x_934_; lean_object* v_val_935_; lean_object* v___x_936_; lean_object* v_val_937_; lean_object* v_val_938_; 
v_val_926_ = lean_ctor_get(v___x_919_, 0);
lean_inc(v_val_926_);
lean_dec_ref_known(v___x_919_, 1);
v_snd_927_ = lean_ctor_get(v_val_926_, 1);
lean_inc(v_snd_927_);
v_fst_928_ = lean_ctor_get(v_val_926_, 0);
lean_inc(v_fst_928_);
lean_dec(v_val_926_);
v_fst_929_ = lean_ctor_get(v_snd_927_, 0);
lean_inc(v_fst_929_);
v_snd_930_ = lean_ctor_get(v_snd_927_, 1);
lean_inc(v_snd_930_);
lean_dec(v_snd_927_);
v___x_931_ = lean_unsigned_to_nat(1u);
v___x_932_ = lean_nat_shiftr(v_fst_928_, v___x_931_);
v_val_933_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(v_aig_907_, v___x_932_, v_state_909_);
v___x_934_ = lean_nat_shiftr(v_fst_929_, v___x_931_);
v_val_935_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(v_aig_907_, v___x_934_, v_val_933_);
v___x_936_ = lean_nat_shiftr(v_snd_930_, v___x_931_);
v_val_937_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(v_aig_907_, v___x_936_, v_val_935_);
v_val_938_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___redArg(v_val_937_, v_fst_928_, v_fst_929_, v_snd_930_, v_upper_908_);
lean_dec(v_snd_930_);
lean_dec(v_fst_929_);
lean_dec(v_fst_928_);
return v_val_938_;
}
}
}
}
else
{
lean_dec(v_upper_908_);
return v_state_909_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg___boxed(lean_object* v_aig_939_, lean_object* v_upper_940_, lean_object* v_state_941_){
_start:
{
lean_object* v_res_942_; 
v_res_942_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(v_aig_939_, v_upper_940_, v_state_941_);
lean_dec_ref(v_aig_939_);
return v_res_942_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go(lean_object* v_00_u03b1_943_, lean_object* v_inst_944_, lean_object* v_inst_945_, lean_object* v_aig_946_, lean_object* v_upper_947_, lean_object* v_h_948_, lean_object* v_state_949_){
_start:
{
lean_object* v___x_950_; 
v___x_950_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___redArg(v_aig_946_, v_upper_947_, v_state_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___boxed(lean_object* v_00_u03b1_951_, lean_object* v_inst_952_, lean_object* v_inst_953_, lean_object* v_aig_954_, lean_object* v_upper_955_, lean_object* v_h_956_, lean_object* v_state_957_){
_start:
{
lean_object* v_res_958_; 
v_res_958_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go(v_00_u03b1_951_, v_inst_952_, v_inst_953_, v_aig_954_, v_upper_955_, v_h_956_, v_state_957_);
lean_dec_ref(v_aig_954_);
lean_dec_ref(v_inst_953_);
lean_dec_ref(v_inst_952_);
return v_res_958_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go_match__103_splitter___redArg(lean_object* v_decl_959_, lean_object* v_h__1_960_, lean_object* v_h__2_961_, lean_object* v_h__3_962_){
_start:
{
switch(lean_obj_tag(v_decl_959_))
{
case 0:
{
lean_object* v___x_963_; 
lean_dec(v_h__3_962_);
lean_dec(v_h__2_961_);
v___x_963_ = lean_apply_1(v_h__1_960_, lean_box(0));
return v___x_963_;
}
case 1:
{
lean_object* v_idx_964_; lean_object* v___x_965_; 
lean_dec(v_h__3_962_);
lean_dec(v_h__1_960_);
v_idx_964_ = lean_ctor_get(v_decl_959_, 0);
lean_inc(v_idx_964_);
lean_dec_ref_known(v_decl_959_, 1);
v___x_965_ = lean_apply_2(v_h__2_961_, v_idx_964_, lean_box(0));
return v___x_965_;
}
default: 
{
lean_object* v_l_966_; lean_object* v_r_967_; lean_object* v___x_968_; 
lean_dec(v_h__2_961_);
lean_dec(v_h__1_960_);
v_l_966_ = lean_ctor_get(v_decl_959_, 0);
lean_inc(v_l_966_);
v_r_967_ = lean_ctor_get(v_decl_959_, 1);
lean_inc(v_r_967_);
lean_dec_ref_known(v_decl_959_, 2);
v___x_968_ = lean_apply_3(v_h__3_962_, v_l_966_, v_r_967_, lean_box(0));
return v___x_968_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go_match__103_splitter(lean_object* v_00_u03b1_969_, lean_object* v_motive_970_, lean_object* v_decl_971_, lean_object* v_h__1_972_, lean_object* v_h__2_973_, lean_object* v_h__3_974_){
_start:
{
switch(lean_obj_tag(v_decl_971_))
{
case 0:
{
lean_object* v___x_975_; 
lean_dec(v_h__3_974_);
lean_dec(v_h__2_973_);
v___x_975_ = lean_apply_1(v_h__1_972_, lean_box(0));
return v___x_975_;
}
case 1:
{
lean_object* v_idx_976_; lean_object* v___x_977_; 
lean_dec(v_h__3_974_);
lean_dec(v_h__1_972_);
v_idx_976_ = lean_ctor_get(v_decl_971_, 0);
lean_inc(v_idx_976_);
lean_dec_ref_known(v_decl_971_, 1);
v___x_977_ = lean_apply_2(v_h__2_973_, v_idx_976_, lean_box(0));
return v___x_977_;
}
default: 
{
lean_object* v_l_978_; lean_object* v_r_979_; lean_object* v___x_980_; 
lean_dec(v_h__2_973_);
lean_dec(v_h__1_972_);
v_l_978_ = lean_ctor_get(v_decl_971_, 0);
lean_inc(v_l_978_);
v_r_979_ = lean_ctor_get(v_decl_971_, 1);
lean_inc(v_r_979_);
lean_dec_ref_known(v_decl_971_, 2);
v___x_980_ = lean_apply_3(v_h__3_974_, v_l_978_, v_r_979_, lean_box(0));
return v___x_980_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go_match__81_splitter___redArg(lean_object* v_x_981_, lean_object* v_h__1_982_, lean_object* v_h__2_983_){
_start:
{
if (lean_obj_tag(v_x_981_) == 0)
{
lean_object* v___x_984_; 
lean_dec(v_h__1_982_);
v___x_984_ = lean_apply_1(v_h__2_983_, lean_box(0));
return v___x_984_;
}
else
{
lean_object* v_val_985_; lean_object* v_snd_986_; lean_object* v_fst_987_; lean_object* v_fst_988_; lean_object* v_snd_989_; lean_object* v___x_990_; 
lean_dec(v_h__2_983_);
v_val_985_ = lean_ctor_get(v_x_981_, 0);
lean_inc(v_val_985_);
lean_dec_ref_known(v_x_981_, 1);
v_snd_986_ = lean_ctor_get(v_val_985_, 1);
lean_inc(v_snd_986_);
v_fst_987_ = lean_ctor_get(v_val_985_, 0);
lean_inc(v_fst_987_);
lean_dec(v_val_985_);
v_fst_988_ = lean_ctor_get(v_snd_986_, 0);
lean_inc(v_fst_988_);
v_snd_989_ = lean_ctor_get(v_snd_986_, 1);
lean_inc(v_snd_989_);
lean_dec(v_snd_986_);
v___x_990_ = lean_apply_4(v_h__1_982_, v_fst_987_, v_fst_988_, v_snd_989_, lean_box(0));
return v___x_990_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go_match__81_splitter(lean_object* v_motive_991_, lean_object* v_x_992_, lean_object* v_h__1_993_, lean_object* v_h__2_994_){
_start:
{
if (lean_obj_tag(v_x_992_) == 0)
{
lean_object* v___x_995_; 
lean_dec(v_h__1_993_);
v___x_995_ = lean_apply_1(v_h__2_994_, lean_box(0));
return v___x_995_;
}
else
{
lean_object* v_val_996_; lean_object* v_snd_997_; lean_object* v_fst_998_; lean_object* v_fst_999_; lean_object* v_snd_1000_; lean_object* v___x_1001_; 
lean_dec(v_h__2_994_);
v_val_996_ = lean_ctor_get(v_x_992_, 0);
lean_inc(v_val_996_);
lean_dec_ref_known(v_x_992_, 1);
v_snd_997_ = lean_ctor_get(v_val_996_, 1);
lean_inc(v_snd_997_);
v_fst_998_ = lean_ctor_get(v_val_996_, 0);
lean_inc(v_fst_998_);
lean_dec(v_val_996_);
v_fst_999_ = lean_ctor_get(v_snd_997_, 0);
lean_inc(v_fst_999_);
v_snd_1000_ = lean_ctor_get(v_snd_997_, 1);
lean_inc(v_snd_1000_);
lean_dec(v_snd_997_);
v___x_1001_ = lean_apply_4(v_h__1_993_, v_fst_998_, v_fst_999_, v_snd_1000_, lean_box(0));
return v___x_1001_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___redArg(lean_object* v_cache_1002_, lean_object* v_idx_1003_){
_start:
{
uint8_t v___x_1004_; lean_object* v___x_1005_; lean_object* v_out_1006_; 
v___x_1004_ = 1;
v___x_1005_ = lean_box(v___x_1004_);
v_out_1006_ = lean_array_fset(v_cache_1002_, v_idx_1003_, v___x_1005_);
return v_out_1006_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_cache_1007_, lean_object* v_idx_1008_){
_start:
{
lean_object* v_res_1009_; 
v_res_1009_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___redArg(v_cache_1007_, v_idx_1008_);
lean_dec(v_idx_1008_);
return v_res_1009_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___redArg(lean_object* v_inst_1010_, lean_object* v_inst_1011_, lean_object* v_aig_1012_, lean_object* v_a_1013_, lean_object* v_state_1014_, lean_object* v_idx_1015_){
_start:
{
lean_object* v_cnf_1016_; lean_object* v_cache_1017_; lean_object* v___x_1019_; uint8_t v_isShared_1020_; uint8_t v_isSharedCheck_1025_; 
v_cnf_1016_ = lean_ctor_get(v_state_1014_, 0);
v_cache_1017_ = lean_ctor_get(v_state_1014_, 1);
v_isSharedCheck_1025_ = !lean_is_exclusive(v_state_1014_);
if (v_isSharedCheck_1025_ == 0)
{
v___x_1019_ = v_state_1014_;
v_isShared_1020_ = v_isSharedCheck_1025_;
goto v_resetjp_1018_;
}
else
{
lean_inc(v_cache_1017_);
lean_inc(v_cnf_1016_);
lean_dec(v_state_1014_);
v___x_1019_ = lean_box(0);
v_isShared_1020_ = v_isSharedCheck_1025_;
goto v_resetjp_1018_;
}
v_resetjp_1018_:
{
lean_object* v_val_1021_; lean_object* v___x_1023_; 
v_val_1021_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___redArg(v_cache_1017_, v_idx_1015_);
if (v_isShared_1020_ == 0)
{
lean_ctor_set(v___x_1019_, 1, v_val_1021_);
v___x_1023_ = v___x_1019_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v_cnf_1016_);
lean_ctor_set(v_reuseFailAlloc_1024_, 1, v_val_1021_);
v___x_1023_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
return v___x_1023_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___redArg___boxed(lean_object* v_inst_1026_, lean_object* v_inst_1027_, lean_object* v_aig_1028_, lean_object* v_a_1029_, lean_object* v_state_1030_, lean_object* v_idx_1031_){
_start:
{
lean_object* v_res_1032_; 
v_res_1032_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___redArg(v_inst_1026_, v_inst_1027_, v_aig_1028_, v_a_1029_, v_state_1030_, v_idx_1031_);
lean_dec(v_idx_1031_);
lean_dec(v_a_1029_);
lean_dec_ref(v_aig_1028_);
lean_dec_ref(v_inst_1027_);
lean_dec_ref(v_inst_1026_);
return v_res_1032_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___redArg(lean_object* v_aig_1033_, lean_object* v_root_1034_){
_start:
{
lean_object* v_decls_1035_; lean_object* v___x_1036_; 
v_decls_1035_ = lean_ctor_get(v_aig_1033_, 0);
v___x_1036_ = lean_array_fget_borrowed(v_decls_1035_, v_root_1034_);
if (lean_obj_tag(v___x_1036_) == 2)
{
lean_object* v_l_1037_; lean_object* v_r_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; uint8_t v___x_1042_; 
v_l_1037_ = lean_ctor_get(v___x_1036_, 0);
v_r_1038_ = lean_ctor_get(v___x_1036_, 1);
v___x_1039_ = lean_unsigned_to_nat(1u);
v___x_1040_ = lean_nat_land(v___x_1039_, v_l_1037_);
v___x_1041_ = lean_unsigned_to_nat(0u);
v___x_1042_ = lean_nat_dec_eq(v___x_1040_, v___x_1041_);
lean_dec(v___x_1040_);
if (v___x_1042_ == 0)
{
lean_object* v___x_1043_; uint8_t v___x_1044_; 
v___x_1043_ = lean_nat_land(v___x_1039_, v_r_1038_);
v___x_1044_ = lean_nat_dec_eq(v___x_1043_, v___x_1041_);
lean_dec(v___x_1043_);
if (v___x_1044_ == 0)
{
lean_object* v___x_1045_; lean_object* v___x_1046_; 
v___x_1045_ = lean_nat_shiftr(v_l_1037_, v___x_1039_);
v___x_1046_ = lean_array_fget_borrowed(v_decls_1035_, v___x_1045_);
lean_dec(v___x_1045_);
if (lean_obj_tag(v___x_1046_) == 2)
{
lean_object* v_l_1047_; lean_object* v_r_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; 
v_l_1047_ = lean_ctor_get(v___x_1046_, 0);
v_r_1048_ = lean_ctor_get(v___x_1046_, 1);
v___x_1049_ = lean_nat_shiftr(v_r_1038_, v___x_1039_);
v___x_1050_ = lean_array_fget_borrowed(v_decls_1035_, v___x_1049_);
lean_dec(v___x_1049_);
if (lean_obj_tag(v___x_1050_) == 2)
{
lean_object* v_l_1051_; lean_object* v_r_1052_; lean_object* v___x_1053_; 
v_l_1051_ = lean_ctor_get(v___x_1050_, 0);
v_r_1052_ = lean_ctor_get(v___x_1050_, 1);
lean_inc(v_r_1048_);
lean_inc(v_l_1047_);
v___x_1053_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte_go___redArg(v_l_1047_, v_r_1048_, v_l_1051_, v_r_1052_);
return v___x_1053_;
}
else
{
lean_object* v___x_1054_; 
v___x_1054_ = lean_box(0);
return v___x_1054_;
}
}
else
{
lean_object* v___x_1055_; 
v___x_1055_ = lean_box(0);
return v___x_1055_;
}
}
else
{
lean_object* v___x_1056_; 
v___x_1056_ = lean_box(0);
return v___x_1056_;
}
}
else
{
lean_object* v___x_1057_; 
v___x_1057_ = lean_box(0);
return v___x_1057_;
}
}
else
{
lean_object* v___x_1058_; 
v___x_1058_ = lean_box(0);
return v___x_1058_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___redArg___boxed(lean_object* v_aig_1059_, lean_object* v_root_1060_){
_start:
{
lean_object* v_res_1061_; 
v_res_1061_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___redArg(v_aig_1059_, v_root_1060_);
lean_dec(v_root_1060_);
lean_dec_ref(v_aig_1059_);
return v_res_1061_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___redArg(lean_object* v_cache_1062_, lean_object* v_idx_1063_){
_start:
{
uint8_t v___x_1064_; lean_object* v___x_1065_; lean_object* v_out_1066_; 
v___x_1064_ = 1;
v___x_1065_ = lean_box(v___x_1064_);
v_out_1066_ = lean_array_fset(v_cache_1062_, v_idx_1063_, v___x_1065_);
return v_out_1066_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_cache_1067_, lean_object* v_idx_1068_){
_start:
{
lean_object* v_res_1069_; 
v_res_1069_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___redArg(v_cache_1067_, v_idx_1068_);
lean_dec(v_idx_1068_);
return v_res_1069_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___redArg(lean_object* v_inst_1070_, lean_object* v_inst_1071_, lean_object* v_aig_1072_, lean_object* v_state_1073_, lean_object* v_idx_1074_){
_start:
{
lean_object* v_cnf_1075_; lean_object* v_cache_1076_; lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1086_; 
v_cnf_1075_ = lean_ctor_get(v_state_1073_, 0);
v_cache_1076_ = lean_ctor_get(v_state_1073_, 1);
v_isSharedCheck_1086_ = !lean_is_exclusive(v_state_1073_);
if (v_isSharedCheck_1086_ == 0)
{
v___x_1078_ = v_state_1073_;
v_isShared_1079_ = v_isSharedCheck_1086_;
goto v_resetjp_1077_;
}
else
{
lean_inc(v_cache_1076_);
lean_inc(v_cnf_1075_);
lean_dec(v_state_1073_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1086_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
lean_object* v_val_1080_; lean_object* v_newCnf_1081_; lean_object* v___x_1082_; lean_object* v___x_1084_; 
v_val_1080_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___redArg(v_cache_1076_, v_idx_1074_);
v_newCnf_1081_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_falseToCNF___redArg(v_idx_1074_);
v___x_1082_ = l_Array_append___redArg(v_cnf_1075_, v_newCnf_1081_);
lean_dec_ref(v_newCnf_1081_);
if (v_isShared_1079_ == 0)
{
lean_ctor_set(v___x_1078_, 1, v_val_1080_);
lean_ctor_set(v___x_1078_, 0, v___x_1082_);
v___x_1084_ = v___x_1078_;
goto v_reusejp_1083_;
}
else
{
lean_object* v_reuseFailAlloc_1085_; 
v_reuseFailAlloc_1085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1085_, 0, v___x_1082_);
lean_ctor_set(v_reuseFailAlloc_1085_, 1, v_val_1080_);
v___x_1084_ = v_reuseFailAlloc_1085_;
goto v_reusejp_1083_;
}
v_reusejp_1083_:
{
return v___x_1084_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___redArg___boxed(lean_object* v_inst_1087_, lean_object* v_inst_1088_, lean_object* v_aig_1089_, lean_object* v_state_1090_, lean_object* v_idx_1091_){
_start:
{
lean_object* v_res_1092_; 
v_res_1092_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___redArg(v_inst_1087_, v_inst_1088_, v_aig_1089_, v_state_1090_, v_idx_1091_);
lean_dec_ref(v_aig_1089_);
lean_dec_ref(v_inst_1088_);
lean_dec_ref(v_inst_1087_);
return v_res_1092_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___redArg(lean_object* v_cache_1093_, lean_object* v_cond_1094_, lean_object* v_ifTrue_1095_, lean_object* v_ifFalse_1096_, lean_object* v_idx_1097_){
_start:
{
uint8_t v___x_1098_; lean_object* v___x_1099_; lean_object* v_out_1100_; 
v___x_1098_ = 1;
v___x_1099_ = lean_box(v___x_1098_);
v_out_1100_ = lean_array_fset(v_cache_1093_, v_idx_1097_, v___x_1099_);
return v_out_1100_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___redArg___boxed(lean_object* v_cache_1101_, lean_object* v_cond_1102_, lean_object* v_ifTrue_1103_, lean_object* v_ifFalse_1104_, lean_object* v_idx_1105_){
_start:
{
lean_object* v_res_1106_; 
v_res_1106_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___redArg(v_cache_1101_, v_cond_1102_, v_ifTrue_1103_, v_ifFalse_1104_, v_idx_1105_);
lean_dec(v_idx_1105_);
lean_dec(v_ifFalse_1104_);
lean_dec(v_ifTrue_1103_);
lean_dec(v_cond_1102_);
return v_res_1106_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___redArg(lean_object* v_inst_1107_, lean_object* v_inst_1108_, lean_object* v_aig_1109_, lean_object* v_state_1110_, lean_object* v_cond_1111_, lean_object* v_ifTrue_1112_, lean_object* v_ifFalse_1113_, lean_object* v_idx_1114_){
_start:
{
lean_object* v_cnf_1115_; lean_object* v_cache_1116_; lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1154_; 
v_cnf_1115_ = lean_ctor_get(v_state_1110_, 0);
v_cache_1116_ = lean_ctor_get(v_state_1110_, 1);
v_isSharedCheck_1154_ = !lean_is_exclusive(v_state_1110_);
if (v_isSharedCheck_1154_ == 0)
{
v___x_1118_ = v_state_1110_;
v_isShared_1119_ = v_isSharedCheck_1154_;
goto v_resetjp_1117_;
}
else
{
lean_inc(v_cache_1116_);
lean_inc(v_cnf_1115_);
lean_dec(v_state_1110_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1154_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; uint8_t v___y_1125_; uint8_t v___y_1126_; uint8_t v___y_1127_; uint8_t v___y_1135_; uint8_t v___y_1136_; uint8_t v___y_1143_; lean_object* v___x_1149_; lean_object* v___x_1150_; uint8_t v___x_1151_; 
v___x_1120_ = lean_unsigned_to_nat(1u);
v___x_1121_ = lean_nat_shiftr(v_cond_1111_, v___x_1120_);
v___x_1122_ = lean_nat_shiftr(v_ifTrue_1112_, v___x_1120_);
v___x_1123_ = lean_nat_shiftr(v_ifFalse_1113_, v___x_1120_);
v___x_1149_ = lean_nat_land(v___x_1120_, v_cond_1111_);
v___x_1150_ = lean_unsigned_to_nat(0u);
v___x_1151_ = lean_nat_dec_eq(v___x_1149_, v___x_1150_);
lean_dec(v___x_1149_);
if (v___x_1151_ == 0)
{
uint8_t v___x_1152_; 
v___x_1152_ = 1;
v___y_1143_ = v___x_1152_;
goto v___jp_1142_;
}
else
{
uint8_t v___x_1153_; 
v___x_1153_ = 0;
v___y_1143_ = v___x_1153_;
goto v___jp_1142_;
}
v___jp_1124_:
{
lean_object* v_val_1128_; lean_object* v_newCnf_1129_; lean_object* v___x_1130_; lean_object* v___x_1132_; 
v_val_1128_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___redArg(v_cache_1116_, v_cond_1111_, v_ifTrue_1112_, v_ifFalse_1113_, v_idx_1114_);
v_newCnf_1129_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_iteToCNF___redArg(v_idx_1114_, v___x_1121_, v___x_1122_, v___x_1123_, v___y_1126_, v___y_1125_, v___y_1127_);
v___x_1130_ = l_Array_append___redArg(v_cnf_1115_, v_newCnf_1129_);
lean_dec_ref(v_newCnf_1129_);
if (v_isShared_1119_ == 0)
{
lean_ctor_set(v___x_1118_, 1, v_val_1128_);
lean_ctor_set(v___x_1118_, 0, v___x_1130_);
v___x_1132_ = v___x_1118_;
goto v_reusejp_1131_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v___x_1130_);
lean_ctor_set(v_reuseFailAlloc_1133_, 1, v_val_1128_);
v___x_1132_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1131_;
}
v_reusejp_1131_:
{
return v___x_1132_;
}
}
v___jp_1134_:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; uint8_t v___x_1139_; 
v___x_1137_ = lean_nat_land(v___x_1120_, v_ifFalse_1113_);
v___x_1138_ = lean_unsigned_to_nat(0u);
v___x_1139_ = lean_nat_dec_eq(v___x_1137_, v___x_1138_);
lean_dec(v___x_1137_);
if (v___x_1139_ == 0)
{
uint8_t v___x_1140_; 
v___x_1140_ = 1;
v___y_1125_ = v___y_1136_;
v___y_1126_ = v___y_1135_;
v___y_1127_ = v___x_1140_;
goto v___jp_1124_;
}
else
{
uint8_t v___x_1141_; 
v___x_1141_ = 0;
v___y_1125_ = v___y_1136_;
v___y_1126_ = v___y_1135_;
v___y_1127_ = v___x_1141_;
goto v___jp_1124_;
}
}
v___jp_1142_:
{
lean_object* v___x_1144_; lean_object* v___x_1145_; uint8_t v___x_1146_; 
v___x_1144_ = lean_nat_land(v___x_1120_, v_ifTrue_1112_);
v___x_1145_ = lean_unsigned_to_nat(0u);
v___x_1146_ = lean_nat_dec_eq(v___x_1144_, v___x_1145_);
lean_dec(v___x_1144_);
if (v___x_1146_ == 0)
{
uint8_t v___x_1147_; 
v___x_1147_ = 1;
v___y_1135_ = v___y_1143_;
v___y_1136_ = v___x_1147_;
goto v___jp_1134_;
}
else
{
uint8_t v___x_1148_; 
v___x_1148_ = 0;
v___y_1135_ = v___y_1143_;
v___y_1136_ = v___x_1148_;
goto v___jp_1134_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___redArg___boxed(lean_object* v_inst_1155_, lean_object* v_inst_1156_, lean_object* v_aig_1157_, lean_object* v_state_1158_, lean_object* v_cond_1159_, lean_object* v_ifTrue_1160_, lean_object* v_ifFalse_1161_, lean_object* v_idx_1162_){
_start:
{
lean_object* v_res_1163_; 
v_res_1163_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___redArg(v_inst_1155_, v_inst_1156_, v_aig_1157_, v_state_1158_, v_cond_1159_, v_ifTrue_1160_, v_ifFalse_1161_, v_idx_1162_);
lean_dec(v_ifFalse_1161_);
lean_dec(v_ifTrue_1160_);
lean_dec(v_cond_1159_);
lean_dec_ref(v_aig_1157_);
lean_dec_ref(v_inst_1156_);
lean_dec_ref(v_inst_1155_);
return v_res_1163_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___redArg(lean_object* v_lhs_1164_, lean_object* v_rhs_1165_, lean_object* v_cache_1166_, lean_object* v_idx_1167_){
_start:
{
uint8_t v___x_1168_; lean_object* v___x_1169_; lean_object* v_out_1170_; 
v___x_1168_ = 1;
v___x_1169_ = lean_box(v___x_1168_);
v_out_1170_ = lean_array_fset(v_cache_1166_, v_idx_1167_, v___x_1169_);
return v_out_1170_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___redArg___boxed(lean_object* v_lhs_1171_, lean_object* v_rhs_1172_, lean_object* v_cache_1173_, lean_object* v_idx_1174_){
_start:
{
lean_object* v_res_1175_; 
v_res_1175_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___redArg(v_lhs_1171_, v_rhs_1172_, v_cache_1173_, v_idx_1174_);
lean_dec(v_idx_1174_);
lean_dec(v_rhs_1172_);
lean_dec(v_lhs_1171_);
return v_res_1175_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___redArg(lean_object* v_inst_1176_, lean_object* v_inst_1177_, lean_object* v_aig_1178_, lean_object* v_lhs_1179_, lean_object* v_rhs_1180_, lean_object* v_state_1181_, lean_object* v_idx_1182_){
_start:
{
lean_object* v_cnf_1183_; lean_object* v_cache_1184_; lean_object* v___x_1186_; uint8_t v_isShared_1187_; uint8_t v_isSharedCheck_1212_; 
v_cnf_1183_ = lean_ctor_get(v_state_1181_, 0);
v_cache_1184_ = lean_ctor_get(v_state_1181_, 1);
v_isSharedCheck_1212_ = !lean_is_exclusive(v_state_1181_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1186_ = v_state_1181_;
v_isShared_1187_ = v_isSharedCheck_1212_;
goto v_resetjp_1185_;
}
else
{
lean_inc(v_cache_1184_);
lean_inc(v_cnf_1183_);
lean_dec(v_state_1181_);
v___x_1186_ = lean_box(0);
v_isShared_1187_ = v_isSharedCheck_1212_;
goto v_resetjp_1185_;
}
v_resetjp_1185_:
{
lean_object* v___x_1188_; lean_object* v___x_1189_; lean_object* v___x_1190_; uint8_t v___y_1192_; uint8_t v___y_1193_; uint8_t v___y_1201_; lean_object* v___x_1207_; lean_object* v___x_1208_; uint8_t v___x_1209_; 
v___x_1188_ = lean_unsigned_to_nat(1u);
v___x_1189_ = lean_nat_shiftr(v_lhs_1179_, v___x_1188_);
v___x_1190_ = lean_nat_shiftr(v_rhs_1180_, v___x_1188_);
v___x_1207_ = lean_nat_land(v___x_1188_, v_lhs_1179_);
v___x_1208_ = lean_unsigned_to_nat(0u);
v___x_1209_ = lean_nat_dec_eq(v___x_1207_, v___x_1208_);
lean_dec(v___x_1207_);
if (v___x_1209_ == 0)
{
uint8_t v___x_1210_; 
v___x_1210_ = 1;
v___y_1201_ = v___x_1210_;
goto v___jp_1200_;
}
else
{
uint8_t v___x_1211_; 
v___x_1211_ = 0;
v___y_1201_ = v___x_1211_;
goto v___jp_1200_;
}
v___jp_1191_:
{
lean_object* v_val_1194_; lean_object* v_newCnf_1195_; lean_object* v___x_1196_; lean_object* v___x_1198_; 
v_val_1194_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___redArg(v_lhs_1179_, v_rhs_1180_, v_cache_1184_, v_idx_1182_);
v_newCnf_1195_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_Decl_gateToCNF___redArg(v_idx_1182_, v___x_1189_, v___x_1190_, v___y_1192_, v___y_1193_);
v___x_1196_ = l_Array_append___redArg(v_cnf_1183_, v_newCnf_1195_);
lean_dec_ref(v_newCnf_1195_);
if (v_isShared_1187_ == 0)
{
lean_ctor_set(v___x_1186_, 1, v_val_1194_);
lean_ctor_set(v___x_1186_, 0, v___x_1196_);
v___x_1198_ = v___x_1186_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v___x_1196_);
lean_ctor_set(v_reuseFailAlloc_1199_, 1, v_val_1194_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
v___jp_1200_:
{
lean_object* v___x_1202_; lean_object* v___x_1203_; uint8_t v___x_1204_; 
v___x_1202_ = lean_nat_land(v___x_1188_, v_rhs_1180_);
v___x_1203_ = lean_unsigned_to_nat(0u);
v___x_1204_ = lean_nat_dec_eq(v___x_1202_, v___x_1203_);
lean_dec(v___x_1202_);
if (v___x_1204_ == 0)
{
uint8_t v___x_1205_; 
v___x_1205_ = 1;
v___y_1192_ = v___y_1201_;
v___y_1193_ = v___x_1205_;
goto v___jp_1191_;
}
else
{
uint8_t v___x_1206_; 
v___x_1206_ = 0;
v___y_1192_ = v___y_1201_;
v___y_1193_ = v___x_1206_;
goto v___jp_1191_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___redArg___boxed(lean_object* v_inst_1213_, lean_object* v_inst_1214_, lean_object* v_aig_1215_, lean_object* v_lhs_1216_, lean_object* v_rhs_1217_, lean_object* v_state_1218_, lean_object* v_idx_1219_){
_start:
{
lean_object* v_res_1220_; 
v_res_1220_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___redArg(v_inst_1213_, v_inst_1214_, v_aig_1215_, v_lhs_1216_, v_rhs_1217_, v_state_1218_, v_idx_1219_);
lean_dec(v_rhs_1217_);
lean_dec(v_lhs_1216_);
lean_dec_ref(v_aig_1215_);
lean_dec_ref(v_inst_1214_);
lean_dec_ref(v_inst_1213_);
return v_res_1220_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(lean_object* v_inst_1221_, lean_object* v_inst_1222_, lean_object* v_aig_1223_, lean_object* v_upper_1224_, lean_object* v_state_1225_){
_start:
{
lean_object* v_cache_1226_; lean_object* v___x_1227_; uint8_t v___x_1228_; 
v_cache_1226_ = lean_ctor_get(v_state_1225_, 1);
v___x_1227_ = lean_array_fget_borrowed(v_cache_1226_, v_upper_1224_);
v___x_1228_ = lean_unbox(v___x_1227_);
if (v___x_1228_ == 0)
{
lean_object* v_decls_1229_; lean_object* v_decl_1230_; 
v_decls_1229_ = lean_ctor_get(v_aig_1223_, 0);
v_decl_1230_ = lean_array_fget_borrowed(v_decls_1229_, v_upper_1224_);
switch(lean_obj_tag(v_decl_1230_))
{
case 0:
{
lean_object* v___x_1231_; 
v___x_1231_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___redArg(v_inst_1221_, v_inst_1222_, v_aig_1223_, v_state_1225_, v_upper_1224_);
return v___x_1231_;
}
case 1:
{
lean_object* v_idx_1232_; lean_object* v___x_1233_; 
v_idx_1232_ = lean_ctor_get(v_decl_1230_, 0);
v___x_1233_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___redArg(v_inst_1221_, v_inst_1222_, v_aig_1223_, v_idx_1232_, v_state_1225_, v_upper_1224_);
lean_dec(v_upper_1224_);
return v___x_1233_;
}
default: 
{
lean_object* v_l_1234_; lean_object* v_r_1235_; lean_object* v___x_1236_; 
v_l_1234_ = lean_ctor_get(v_decl_1230_, 0);
v_r_1235_ = lean_ctor_get(v_decl_1230_, 1);
v___x_1236_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___redArg(v_aig_1223_, v_upper_1224_);
if (lean_obj_tag(v___x_1236_) == 0)
{
lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v_val_1239_; lean_object* v___x_1240_; lean_object* v_val_1241_; lean_object* v___x_1242_; 
v___x_1237_ = lean_unsigned_to_nat(1u);
v___x_1238_ = lean_nat_shiftr(v_l_1234_, v___x_1237_);
v_val_1239_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1221_, v_inst_1222_, v_aig_1223_, v___x_1238_, v_state_1225_);
v___x_1240_ = lean_nat_shiftr(v_r_1235_, v___x_1237_);
v_val_1241_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1221_, v_inst_1222_, v_aig_1223_, v___x_1240_, v_val_1239_);
v___x_1242_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___redArg(v_inst_1221_, v_inst_1222_, v_aig_1223_, v_l_1234_, v_r_1235_, v_val_1241_, v_upper_1224_);
return v___x_1242_;
}
else
{
lean_object* v_val_1243_; lean_object* v_snd_1244_; lean_object* v_fst_1245_; lean_object* v_fst_1246_; lean_object* v_snd_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v_val_1250_; lean_object* v___x_1251_; lean_object* v_val_1252_; lean_object* v___x_1253_; lean_object* v_val_1254_; lean_object* v___x_1255_; 
v_val_1243_ = lean_ctor_get(v___x_1236_, 0);
lean_inc(v_val_1243_);
lean_dec_ref_known(v___x_1236_, 1);
v_snd_1244_ = lean_ctor_get(v_val_1243_, 1);
lean_inc(v_snd_1244_);
v_fst_1245_ = lean_ctor_get(v_val_1243_, 0);
lean_inc(v_fst_1245_);
lean_dec(v_val_1243_);
v_fst_1246_ = lean_ctor_get(v_snd_1244_, 0);
lean_inc(v_fst_1246_);
v_snd_1247_ = lean_ctor_get(v_snd_1244_, 1);
lean_inc(v_snd_1247_);
lean_dec(v_snd_1244_);
v___x_1248_ = lean_unsigned_to_nat(1u);
v___x_1249_ = lean_nat_shiftr(v_fst_1245_, v___x_1248_);
v_val_1250_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1221_, v_inst_1222_, v_aig_1223_, v___x_1249_, v_state_1225_);
v___x_1251_ = lean_nat_shiftr(v_fst_1246_, v___x_1248_);
v_val_1252_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1221_, v_inst_1222_, v_aig_1223_, v___x_1251_, v_val_1250_);
v___x_1253_ = lean_nat_shiftr(v_snd_1247_, v___x_1248_);
v_val_1254_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1221_, v_inst_1222_, v_aig_1223_, v___x_1253_, v_val_1252_);
v___x_1255_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___redArg(v_inst_1221_, v_inst_1222_, v_aig_1223_, v_val_1254_, v_fst_1245_, v_fst_1246_, v_snd_1247_, v_upper_1224_);
lean_dec(v_snd_1247_);
lean_dec(v_fst_1246_);
lean_dec(v_fst_1245_);
return v___x_1255_;
}
}
}
}
else
{
lean_dec(v_upper_1224_);
return v_state_1225_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg___boxed(lean_object* v_inst_1256_, lean_object* v_inst_1257_, lean_object* v_aig_1258_, lean_object* v_upper_1259_, lean_object* v_state_1260_){
_start:
{
lean_object* v_res_1261_; 
v_res_1261_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1256_, v_inst_1257_, v_aig_1258_, v_upper_1259_, v_state_1260_);
lean_dec_ref(v_aig_1258_);
lean_dec_ref(v_inst_1257_);
lean_dec_ref(v_inst_1256_);
return v_res_1261_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_x27___redArg(lean_object* v_inst_1262_, lean_object* v_inst_1263_, lean_object* v_entry_1264_, lean_object* v_state_1265_){
_start:
{
lean_object* v_ref_1266_; lean_object* v_aig_1267_; lean_object* v_gate_1268_; lean_object* v___x_1269_; 
v_ref_1266_ = lean_ctor_get(v_entry_1264_, 1);
lean_inc_ref(v_ref_1266_);
v_aig_1267_ = lean_ctor_get(v_entry_1264_, 0);
lean_inc_ref(v_aig_1267_);
lean_dec_ref(v_entry_1264_);
v_gate_1268_ = lean_ctor_get(v_ref_1266_, 0);
lean_inc(v_gate_1268_);
lean_dec_ref(v_ref_1266_);
v___x_1269_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1262_, v_inst_1263_, v_aig_1267_, v_gate_1268_, v_state_1265_);
lean_dec_ref(v_aig_1267_);
return v___x_1269_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_x27___redArg___boxed(lean_object* v_inst_1270_, lean_object* v_inst_1271_, lean_object* v_entry_1272_, lean_object* v_state_1273_){
_start:
{
lean_object* v_res_1274_; 
v_res_1274_ = l_Std_Internal_Sat_AIG_toCNF_x27___redArg(v_inst_1270_, v_inst_1271_, v_entry_1272_, v_state_1273_);
lean_dec_ref(v_inst_1271_);
lean_dec_ref(v_inst_1270_);
return v_res_1274_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_x27(lean_object* v_00_u03b1_1275_, lean_object* v_inst_1276_, lean_object* v_inst_1277_, lean_object* v_entry_1278_, lean_object* v_state_1279_){
_start:
{
lean_object* v___x_1280_; 
v___x_1280_ = l_Std_Internal_Sat_AIG_toCNF_x27___redArg(v_inst_1276_, v_inst_1277_, v_entry_1278_, v_state_1279_);
return v___x_1280_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF_x27___boxed(lean_object* v_00_u03b1_1281_, lean_object* v_inst_1282_, lean_object* v_inst_1283_, lean_object* v_entry_1284_, lean_object* v_state_1285_){
_start:
{
lean_object* v_res_1286_; 
v_res_1286_ = l_Std_Internal_Sat_AIG_toCNF_x27(v_00_u03b1_1281_, v_inst_1282_, v_inst_1283_, v_entry_1284_, v_state_1285_);
lean_dec_ref(v_inst_1283_);
lean_dec_ref(v_inst_1282_);
return v_res_1286_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2(lean_object* v_00_u03b1_1287_, lean_object* v_inst_1288_, lean_object* v_inst_1289_, lean_object* v_aig_1290_, lean_object* v_root_1291_, lean_object* v_h_1292_){
_start:
{
lean_object* v___x_1293_; 
v___x_1293_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___redArg(v_aig_1290_, v_root_1291_);
return v___x_1293_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2___boxed(lean_object* v_00_u03b1_1294_, lean_object* v_inst_1295_, lean_object* v_inst_1296_, lean_object* v_aig_1297_, lean_object* v_root_1298_, lean_object* v_h_1299_){
_start:
{
lean_object* v_res_1300_; 
v_res_1300_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_detectIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__2(v_00_u03b1_1294_, v_inst_1295_, v_inst_1296_, v_aig_1297_, v_root_1298_, v_h_1299_);
lean_dec(v_root_1298_);
lean_dec_ref(v_aig_1297_);
lean_dec_ref(v_inst_1296_);
lean_dec_ref(v_inst_1295_);
return v_res_1300_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0(lean_object* v_00_u03b1_1301_, lean_object* v_inst_1302_, lean_object* v_inst_1303_, lean_object* v_aig_1304_, lean_object* v_upper_1305_, lean_object* v_h_1306_, lean_object* v_state_1307_){
_start:
{
lean_object* v___x_1308_; 
v___x_1308_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___redArg(v_inst_1302_, v_inst_1303_, v_aig_1304_, v_upper_1305_, v_state_1307_);
return v___x_1308_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0___boxed(lean_object* v_00_u03b1_1309_, lean_object* v_inst_1310_, lean_object* v_inst_1311_, lean_object* v_aig_1312_, lean_object* v_upper_1313_, lean_object* v_h_1314_, lean_object* v_state_1315_){
_start:
{
lean_object* v_res_1316_; 
v_res_1316_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0(v_00_u03b1_1309_, v_inst_1310_, v_inst_1311_, v_aig_1312_, v_upper_1313_, v_h_1314_, v_state_1315_);
lean_dec_ref(v_aig_1312_);
lean_dec_ref(v_inst_1311_);
lean_dec_ref(v_inst_1310_);
return v_res_1316_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1317_, lean_object* v_inst_1318_, lean_object* v_inst_1319_, lean_object* v_aig_1320_, lean_object* v_cnf_1321_, lean_object* v_cache_1322_, lean_object* v_idx_1323_, lean_object* v_h_1324_, lean_object* v_htip_1325_){
_start:
{
lean_object* v___x_1326_; 
v___x_1326_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___redArg(v_cache_1322_, v_idx_1323_);
return v___x_1326_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1327_, lean_object* v_inst_1328_, lean_object* v_inst_1329_, lean_object* v_aig_1330_, lean_object* v_cnf_1331_, lean_object* v_cache_1332_, lean_object* v_idx_1333_, lean_object* v_h_1334_, lean_object* v_htip_1335_){
_start:
{
lean_object* v_res_1336_; 
v_res_1336_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0_spec__1(v_00_u03b1_1327_, v_inst_1328_, v_inst_1329_, v_aig_1330_, v_cnf_1331_, v_cache_1332_, v_idx_1333_, v_h_1334_, v_htip_1335_);
lean_dec(v_idx_1333_);
lean_dec_ref(v_cnf_1331_);
lean_dec_ref(v_aig_1330_);
lean_dec_ref(v_inst_1329_);
lean_dec_ref(v_inst_1328_);
return v_res_1336_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0(lean_object* v_00_u03b1_1337_, lean_object* v_inst_1338_, lean_object* v_inst_1339_, lean_object* v_aig_1340_, lean_object* v_state_1341_, lean_object* v_idx_1342_, lean_object* v_h_1343_, lean_object* v_htip_1344_){
_start:
{
lean_object* v___x_1345_; 
v___x_1345_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___redArg(v_inst_1338_, v_inst_1339_, v_aig_1340_, v_state_1341_, v_idx_1342_);
return v___x_1345_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1346_, lean_object* v_inst_1347_, lean_object* v_inst_1348_, lean_object* v_aig_1349_, lean_object* v_state_1350_, lean_object* v_idx_1351_, lean_object* v_h_1352_, lean_object* v_htip_1353_){
_start:
{
lean_object* v_res_1354_; 
v_res_1354_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addFalse___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__0(v_00_u03b1_1346_, v_inst_1347_, v_inst_1348_, v_aig_1349_, v_state_1350_, v_idx_1351_, v_h_1352_, v_htip_1353_);
lean_dec_ref(v_aig_1349_);
lean_dec_ref(v_inst_1348_);
lean_dec_ref(v_inst_1347_);
return v_res_1354_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_1355_, lean_object* v_inst_1356_, lean_object* v_inst_1357_, lean_object* v_aig_1358_, lean_object* v_cnf_1359_, lean_object* v_a_1360_, lean_object* v_cache_1361_, lean_object* v_idx_1362_, lean_object* v_h_1363_, lean_object* v_htip_1364_){
_start:
{
lean_object* v___x_1365_; 
v___x_1365_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___redArg(v_cache_1361_, v_idx_1362_);
return v___x_1365_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_1366_, lean_object* v_inst_1367_, lean_object* v_inst_1368_, lean_object* v_aig_1369_, lean_object* v_cnf_1370_, lean_object* v_a_1371_, lean_object* v_cache_1372_, lean_object* v_idx_1373_, lean_object* v_h_1374_, lean_object* v_htip_1375_){
_start:
{
lean_object* v_res_1376_; 
v_res_1376_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1_spec__3(v_00_u03b1_1366_, v_inst_1367_, v_inst_1368_, v_aig_1369_, v_cnf_1370_, v_a_1371_, v_cache_1372_, v_idx_1373_, v_h_1374_, v_htip_1375_);
lean_dec(v_idx_1373_);
lean_dec(v_a_1371_);
lean_dec_ref(v_cnf_1370_);
lean_dec_ref(v_aig_1369_);
lean_dec_ref(v_inst_1368_);
lean_dec_ref(v_inst_1367_);
return v_res_1376_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1(lean_object* v_00_u03b1_1377_, lean_object* v_inst_1378_, lean_object* v_inst_1379_, lean_object* v_aig_1380_, lean_object* v_a_1381_, lean_object* v_state_1382_, lean_object* v_idx_1383_, lean_object* v_h_1384_, lean_object* v_htip_1385_){
_start:
{
lean_object* v___x_1386_; 
v___x_1386_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___redArg(v_inst_1378_, v_inst_1379_, v_aig_1380_, v_a_1381_, v_state_1382_, v_idx_1383_);
return v___x_1386_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1387_, lean_object* v_inst_1388_, lean_object* v_inst_1389_, lean_object* v_aig_1390_, lean_object* v_a_1391_, lean_object* v_state_1392_, lean_object* v_idx_1393_, lean_object* v_h_1394_, lean_object* v_htip_1395_){
_start:
{
lean_object* v_res_1396_; 
v_res_1396_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addAtom___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__1(v_00_u03b1_1387_, v_inst_1388_, v_inst_1389_, v_aig_1390_, v_a_1391_, v_state_1392_, v_idx_1393_, v_h_1394_, v_htip_1395_);
lean_dec(v_idx_1393_);
lean_dec(v_a_1391_);
lean_dec_ref(v_aig_1390_);
lean_dec_ref(v_inst_1389_);
lean_dec_ref(v_inst_1388_);
return v_res_1396_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6(lean_object* v_00_u03b1_1397_, lean_object* v_inst_1398_, lean_object* v_inst_1399_, lean_object* v_aig_1400_, lean_object* v_cnf_1401_, lean_object* v_lhs_1402_, lean_object* v_rhs_1403_, lean_object* v_cache_1404_, lean_object* v_hlb_1405_, lean_object* v_hrb_1406_, lean_object* v_idx_1407_, lean_object* v_h_1408_, lean_object* v_htip_1409_, lean_object* v_hl_1410_, lean_object* v_hr_1411_){
_start:
{
lean_object* v___x_1412_; 
v___x_1412_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___redArg(v_lhs_1402_, v_rhs_1403_, v_cache_1404_, v_idx_1407_);
return v___x_1412_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6___boxed(lean_object* v_00_u03b1_1413_, lean_object* v_inst_1414_, lean_object* v_inst_1415_, lean_object* v_aig_1416_, lean_object* v_cnf_1417_, lean_object* v_lhs_1418_, lean_object* v_rhs_1419_, lean_object* v_cache_1420_, lean_object* v_hlb_1421_, lean_object* v_hrb_1422_, lean_object* v_idx_1423_, lean_object* v_h_1424_, lean_object* v_htip_1425_, lean_object* v_hl_1426_, lean_object* v_hr_1427_){
_start:
{
lean_object* v_res_1428_; 
v_res_1428_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3_spec__6(v_00_u03b1_1413_, v_inst_1414_, v_inst_1415_, v_aig_1416_, v_cnf_1417_, v_lhs_1418_, v_rhs_1419_, v_cache_1420_, v_hlb_1421_, v_hrb_1422_, v_idx_1423_, v_h_1424_, v_htip_1425_, v_hl_1426_, v_hr_1427_);
lean_dec(v_idx_1423_);
lean_dec(v_rhs_1419_);
lean_dec(v_lhs_1418_);
lean_dec_ref(v_cnf_1417_);
lean_dec_ref(v_aig_1416_);
lean_dec_ref(v_inst_1415_);
lean_dec_ref(v_inst_1414_);
return v_res_1428_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3(lean_object* v_00_u03b1_1429_, lean_object* v_inst_1430_, lean_object* v_inst_1431_, lean_object* v_aig_1432_, lean_object* v_lhs_1433_, lean_object* v_rhs_1434_, lean_object* v_state_1435_, lean_object* v_hlb_1436_, lean_object* v_hrb_1437_, lean_object* v_idx_1438_, lean_object* v_h_1439_, lean_object* v_htip_1440_, lean_object* v_hl_1441_, lean_object* v_hr_1442_){
_start:
{
lean_object* v___x_1443_; 
v___x_1443_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___redArg(v_inst_1430_, v_inst_1431_, v_aig_1432_, v_lhs_1433_, v_rhs_1434_, v_state_1435_, v_idx_1438_);
return v___x_1443_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3___boxed(lean_object* v_00_u03b1_1444_, lean_object* v_inst_1445_, lean_object* v_inst_1446_, lean_object* v_aig_1447_, lean_object* v_lhs_1448_, lean_object* v_rhs_1449_, lean_object* v_state_1450_, lean_object* v_hlb_1451_, lean_object* v_hrb_1452_, lean_object* v_idx_1453_, lean_object* v_h_1454_, lean_object* v_htip_1455_, lean_object* v_hl_1456_, lean_object* v_hr_1457_){
_start:
{
lean_object* v_res_1458_; 
v_res_1458_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addGate___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__3(v_00_u03b1_1444_, v_inst_1445_, v_inst_1446_, v_aig_1447_, v_lhs_1448_, v_rhs_1449_, v_state_1450_, v_hlb_1451_, v_hrb_1452_, v_idx_1453_, v_h_1454_, v_htip_1455_, v_hl_1456_, v_hr_1457_);
lean_dec(v_rhs_1449_);
lean_dec(v_lhs_1448_);
lean_dec_ref(v_aig_1447_);
lean_dec_ref(v_inst_1446_);
lean_dec_ref(v_inst_1445_);
return v_res_1458_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8(lean_object* v_00_u03b1_1459_, lean_object* v_inst_1460_, lean_object* v_inst_1461_, lean_object* v_aig_1462_, lean_object* v_cnf_1463_, lean_object* v_cache_1464_, lean_object* v_cond_1465_, lean_object* v_ifTrue_1466_, lean_object* v_ifFalse_1467_, lean_object* v_idx_1468_, lean_object* v_hcb_1469_, lean_object* v_htb_1470_, lean_object* v_hfb_1471_, lean_object* v_h_1472_, lean_object* v_hltc_1473_, lean_object* v_hltt_1474_, lean_object* v_hltf_1475_, lean_object* v_hc_1476_, lean_object* v_ht_1477_, lean_object* v_hf_1478_, lean_object* v_hdenote_1479_){
_start:
{
lean_object* v___x_1480_; 
v___x_1480_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___redArg(v_cache_1464_, v_cond_1465_, v_ifTrue_1466_, v_ifFalse_1467_, v_idx_1468_);
return v___x_1480_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8___boxed(lean_object** _args){
lean_object* v_00_u03b1_1481_ = _args[0];
lean_object* v_inst_1482_ = _args[1];
lean_object* v_inst_1483_ = _args[2];
lean_object* v_aig_1484_ = _args[3];
lean_object* v_cnf_1485_ = _args[4];
lean_object* v_cache_1486_ = _args[5];
lean_object* v_cond_1487_ = _args[6];
lean_object* v_ifTrue_1488_ = _args[7];
lean_object* v_ifFalse_1489_ = _args[8];
lean_object* v_idx_1490_ = _args[9];
lean_object* v_hcb_1491_ = _args[10];
lean_object* v_htb_1492_ = _args[11];
lean_object* v_hfb_1493_ = _args[12];
lean_object* v_h_1494_ = _args[13];
lean_object* v_hltc_1495_ = _args[14];
lean_object* v_hltt_1496_ = _args[15];
lean_object* v_hltf_1497_ = _args[16];
lean_object* v_hc_1498_ = _args[17];
lean_object* v_ht_1499_ = _args[18];
lean_object* v_hf_1500_ = _args[19];
lean_object* v_hdenote_1501_ = _args[20];
_start:
{
lean_object* v_res_1502_; 
v_res_1502_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_Cache_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4_spec__8(v_00_u03b1_1481_, v_inst_1482_, v_inst_1483_, v_aig_1484_, v_cnf_1485_, v_cache_1486_, v_cond_1487_, v_ifTrue_1488_, v_ifFalse_1489_, v_idx_1490_, v_hcb_1491_, v_htb_1492_, v_hfb_1493_, v_h_1494_, v_hltc_1495_, v_hltt_1496_, v_hltf_1497_, v_hc_1498_, v_ht_1499_, v_hf_1500_, v_hdenote_1501_);
lean_dec(v_idx_1490_);
lean_dec(v_ifFalse_1489_);
lean_dec(v_ifTrue_1488_);
lean_dec(v_cond_1487_);
lean_dec_ref(v_cnf_1485_);
lean_dec_ref(v_aig_1484_);
lean_dec_ref(v_inst_1483_);
lean_dec_ref(v_inst_1482_);
return v_res_1502_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4(lean_object* v_00_u03b1_1503_, lean_object* v_inst_1504_, lean_object* v_inst_1505_, lean_object* v_aig_1506_, lean_object* v_state_1507_, lean_object* v_cond_1508_, lean_object* v_ifTrue_1509_, lean_object* v_ifFalse_1510_, lean_object* v_idx_1511_, lean_object* v_hcb_1512_, lean_object* v_htb_1513_, lean_object* v_hfb_1514_, lean_object* v_h_1515_, lean_object* v_hltc_1516_, lean_object* v_hltt_1517_, lean_object* v_hltf_1518_, lean_object* v_hc_1519_, lean_object* v_ht_1520_, lean_object* v_hf_1521_, lean_object* v_hdenote_1522_){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___redArg(v_inst_1504_, v_inst_1505_, v_aig_1506_, v_state_1507_, v_cond_1508_, v_ifTrue_1509_, v_ifFalse_1510_, v_idx_1511_);
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4___boxed(lean_object** _args){
lean_object* v_00_u03b1_1524_ = _args[0];
lean_object* v_inst_1525_ = _args[1];
lean_object* v_inst_1526_ = _args[2];
lean_object* v_aig_1527_ = _args[3];
lean_object* v_state_1528_ = _args[4];
lean_object* v_cond_1529_ = _args[5];
lean_object* v_ifTrue_1530_ = _args[6];
lean_object* v_ifFalse_1531_ = _args[7];
lean_object* v_idx_1532_ = _args[8];
lean_object* v_hcb_1533_ = _args[9];
lean_object* v_htb_1534_ = _args[10];
lean_object* v_hfb_1535_ = _args[11];
lean_object* v_h_1536_ = _args[12];
lean_object* v_hltc_1537_ = _args[13];
lean_object* v_hltt_1538_ = _args[14];
lean_object* v_hltf_1539_ = _args[15];
lean_object* v_hc_1540_ = _args[16];
lean_object* v_ht_1541_ = _args[17];
lean_object* v_hf_1542_ = _args[18];
lean_object* v_hdenote_1543_ = _args[19];
_start:
{
lean_object* v_res_1544_; 
v_res_1544_ = l___private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_State_addIte___at___00__private_Std_Internal_Sat_AIG_CNF_0__Std_Internal_Sat_AIG_toCNF_x27_go___at___00Std_Internal_Sat_AIG_toCNF_x27_spec__0_spec__4(v_00_u03b1_1524_, v_inst_1525_, v_inst_1526_, v_aig_1527_, v_state_1528_, v_cond_1529_, v_ifTrue_1530_, v_ifFalse_1531_, v_idx_1532_, v_hcb_1533_, v_htb_1534_, v_hfb_1535_, v_h_1536_, v_hltc_1537_, v_hltt_1538_, v_hltf_1539_, v_hc_1540_, v_ht_1541_, v_hf_1542_, v_hdenote_1543_);
lean_dec(v_ifFalse_1531_);
lean_dec(v_ifTrue_1530_);
lean_dec(v_cond_1529_);
lean_dec_ref(v_aig_1527_);
lean_dec_ref(v_inst_1526_);
lean_dec_ref(v_inst_1525_);
return v_res_1544_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF___redArg(lean_object* v_inst_1547_, lean_object* v_inst_1548_, lean_object* v_entry_1549_){
_start:
{
lean_object* v_aig_1550_; lean_object* v_ref_1551_; lean_object* v___x_1552_; lean_object* v_state_1553_; lean_object* v_cnf_1554_; lean_object* v___x_1556_; uint8_t v_isShared_1557_; uint8_t v_isSharedCheck_1574_; 
v_aig_1550_ = lean_ctor_get(v_entry_1549_, 0);
v_ref_1551_ = lean_ctor_get(v_entry_1549_, 1);
lean_inc_ref(v_ref_1551_);
v___x_1552_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg(v_aig_1550_);
v_state_1553_ = l_Std_Internal_Sat_AIG_toCNF_x27___redArg(v_inst_1547_, v_inst_1548_, v_entry_1549_, v___x_1552_);
v_cnf_1554_ = lean_ctor_get(v_state_1553_, 0);
v_isSharedCheck_1574_ = !lean_is_exclusive(v_state_1553_);
if (v_isSharedCheck_1574_ == 0)
{
lean_object* v_unused_1575_; 
v_unused_1575_ = lean_ctor_get(v_state_1553_, 1);
lean_dec(v_unused_1575_);
v___x_1556_ = v_state_1553_;
v_isShared_1557_ = v_isSharedCheck_1574_;
goto v_resetjp_1555_;
}
else
{
lean_inc(v_cnf_1554_);
lean_dec(v_state_1553_);
v___x_1556_ = lean_box(0);
v_isShared_1557_ = v_isSharedCheck_1574_;
goto v_resetjp_1555_;
}
v_resetjp_1555_:
{
lean_object* v_gate_1558_; uint8_t v_invert_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___y_1563_; uint8_t v___y_1564_; 
v_gate_1558_ = lean_ctor_get(v_ref_1551_, 0);
lean_inc(v_gate_1558_);
v_invert_1559_ = lean_ctor_get_uint8(v_ref_1551_, sizeof(void*)*1);
lean_dec_ref(v_ref_1551_);
v___x_1560_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toCNF___redArg___closed__0));
v___x_1561_ = l_ByteArray_empty;
if (v_invert_1559_ == 0)
{
lean_object* v___x_1570_; uint8_t v___x_1571_; 
v___x_1570_ = lean_array_push(v___x_1560_, v_gate_1558_);
v___x_1571_ = 1;
v___y_1563_ = v___x_1570_;
v___y_1564_ = v___x_1571_;
goto v___jp_1562_;
}
else
{
lean_object* v___x_1572_; uint8_t v___x_1573_; 
v___x_1572_ = lean_array_push(v___x_1560_, v_gate_1558_);
v___x_1573_ = 0;
v___y_1563_ = v___x_1572_;
v___y_1564_ = v___x_1573_;
goto v___jp_1562_;
}
v___jp_1562_:
{
lean_object* v___x_1565_; lean_object* v___x_1567_; 
v___x_1565_ = lean_byte_array_push(v___x_1561_, v___y_1564_);
if (v_isShared_1557_ == 0)
{
lean_ctor_set(v___x_1556_, 1, v___x_1565_);
lean_ctor_set(v___x_1556_, 0, v___y_1563_);
v___x_1567_ = v___x_1556_;
goto v_reusejp_1566_;
}
else
{
lean_object* v_reuseFailAlloc_1569_; 
v_reuseFailAlloc_1569_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1569_, 0, v___y_1563_);
lean_ctor_set(v_reuseFailAlloc_1569_, 1, v___x_1565_);
v___x_1567_ = v_reuseFailAlloc_1569_;
goto v_reusejp_1566_;
}
v_reusejp_1566_:
{
lean_object* v___x_1568_; 
v___x_1568_ = lean_array_push(v_cnf_1554_, v___x_1567_);
return v___x_1568_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF___redArg___boxed(lean_object* v_inst_1576_, lean_object* v_inst_1577_, lean_object* v_entry_1578_){
_start:
{
lean_object* v_res_1579_; 
v_res_1579_ = l_Std_Internal_Sat_AIG_toCNF___redArg(v_inst_1576_, v_inst_1577_, v_entry_1578_);
lean_dec_ref(v_inst_1577_);
lean_dec_ref(v_inst_1576_);
return v_res_1579_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF(lean_object* v_00_u03b1_1580_, lean_object* v_inst_1581_, lean_object* v_inst_1582_, lean_object* v_entry_1583_){
_start:
{
lean_object* v_aig_1584_; lean_object* v_ref_1585_; lean_object* v___x_1586_; lean_object* v_state_1587_; lean_object* v_cnf_1588_; lean_object* v___x_1590_; uint8_t v_isShared_1591_; uint8_t v_isSharedCheck_1608_; 
v_aig_1584_ = lean_ctor_get(v_entry_1583_, 0);
v_ref_1585_ = lean_ctor_get(v_entry_1583_, 1);
lean_inc_ref(v_ref_1585_);
v___x_1586_ = l_Std_Internal_Sat_AIG_toCNF_State_empty___redArg(v_aig_1584_);
v_state_1587_ = l_Std_Internal_Sat_AIG_toCNF_x27___redArg(v_inst_1581_, v_inst_1582_, v_entry_1583_, v___x_1586_);
v_cnf_1588_ = lean_ctor_get(v_state_1587_, 0);
v_isSharedCheck_1608_ = !lean_is_exclusive(v_state_1587_);
if (v_isSharedCheck_1608_ == 0)
{
lean_object* v_unused_1609_; 
v_unused_1609_ = lean_ctor_get(v_state_1587_, 1);
lean_dec(v_unused_1609_);
v___x_1590_ = v_state_1587_;
v_isShared_1591_ = v_isSharedCheck_1608_;
goto v_resetjp_1589_;
}
else
{
lean_inc(v_cnf_1588_);
lean_dec(v_state_1587_);
v___x_1590_ = lean_box(0);
v_isShared_1591_ = v_isSharedCheck_1608_;
goto v_resetjp_1589_;
}
v_resetjp_1589_:
{
lean_object* v_gate_1592_; uint8_t v_invert_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___y_1597_; uint8_t v___y_1598_; 
v_gate_1592_ = lean_ctor_get(v_ref_1585_, 0);
lean_inc(v_gate_1592_);
v_invert_1593_ = lean_ctor_get_uint8(v_ref_1585_, sizeof(void*)*1);
lean_dec_ref(v_ref_1585_);
v___x_1594_ = ((lean_object*)(l_Std_Internal_Sat_AIG_toCNF___redArg___closed__0));
v___x_1595_ = l_ByteArray_empty;
if (v_invert_1593_ == 0)
{
lean_object* v___x_1604_; uint8_t v___x_1605_; 
v___x_1604_ = lean_array_push(v___x_1594_, v_gate_1592_);
v___x_1605_ = 1;
v___y_1597_ = v___x_1604_;
v___y_1598_ = v___x_1605_;
goto v___jp_1596_;
}
else
{
lean_object* v___x_1606_; uint8_t v___x_1607_; 
v___x_1606_ = lean_array_push(v___x_1594_, v_gate_1592_);
v___x_1607_ = 0;
v___y_1597_ = v___x_1606_;
v___y_1598_ = v___x_1607_;
goto v___jp_1596_;
}
v___jp_1596_:
{
lean_object* v___x_1599_; lean_object* v___x_1601_; 
v___x_1599_ = lean_byte_array_push(v___x_1595_, v___y_1598_);
if (v_isShared_1591_ == 0)
{
lean_ctor_set(v___x_1590_, 1, v___x_1599_);
lean_ctor_set(v___x_1590_, 0, v___y_1597_);
v___x_1601_ = v___x_1590_;
goto v_reusejp_1600_;
}
else
{
lean_object* v_reuseFailAlloc_1603_; 
v_reuseFailAlloc_1603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1603_, 0, v___y_1597_);
lean_ctor_set(v_reuseFailAlloc_1603_, 1, v___x_1599_);
v___x_1601_ = v_reuseFailAlloc_1603_;
goto v_reusejp_1600_;
}
v_reusejp_1600_:
{
lean_object* v___x_1602_; 
v___x_1602_ = lean_array_push(v_cnf_1588_, v___x_1601_);
return v___x_1602_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_Sat_AIG_toCNF___boxed(lean_object* v_00_u03b1_1610_, lean_object* v_inst_1611_, lean_object* v_inst_1612_, lean_object* v_entry_1613_){
_start:
{
lean_object* v_res_1614_; 
v_res_1614_ = l_Std_Internal_Sat_AIG_toCNF(v_00_u03b1_1610_, v_inst_1611_, v_inst_1612_, v_entry_1613_);
lean_dec_ref(v_inst_1612_);
lean_dec_ref(v_inst_1611_);
return v_res_1614_;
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
