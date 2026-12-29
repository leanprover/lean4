// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Linear.Util
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Linear.LinearM import Lean.Meta.Tactic.Grind.Arith.Util import Init.Data.Int.Gcd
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
lean_object* l_Rat_ofInt(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_instInhabitedRat;
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Rat_mul(lean_object*, lean_object*);
lean_object* l_Rat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_outOfBounds___redArg(lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Linear_linearExt;
lean_object* l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t l_Rat_instDecidableLe(lean_object*, lean_object*);
uint8_t l_Lean_Bool_toLBool(uint8_t);
uint8_t l_Rat_blt(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_Int_gcd(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_shrink(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_isInconsistent___redArg(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
lean_object* l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_instDecidableEqRat_decEq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_throwNotRing___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getZero(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getZero___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOne___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isCommRing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedCommRing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isLinearOrder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isLinearOrder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "expression in two different structure in linarith module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 82, .m_capacity = 82, .m_length = 81, .m_data = "`grind linarith` internal error, structure does not implement `NoNatZeroDivisors`"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "`grind linarith` internal error, structure does not support LE"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLEInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLEInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "`grind linarith` internal error, structure does not support LT"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLTInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLTInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 78, .m_capacity = 78, .m_length = 77, .m_data = "`grind linarith` internal error, structure does not have a lawful LT instance"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "`grind linarith` internal error, structure is not a preorder"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "`grind linarith` internal error, structure is not an ordered module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "`grind linarith` internal error, structure is not an ordered int module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "`grind linarith` internal error, structure is not a linear order"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "`grind linarith` internal error, structure is not a ring"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getRingInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getRingInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "`grind linarith` internal error, structure is not a commutative ring"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getCommRingInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "`grind linarith` internal error, structure is not an ordered ring"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_Linarith_Poly_eval_x3f_spec__0(lean_object*);
static lean_once_cell_t l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0;
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_eval_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_eval_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Nat_cast___at___00Lean_Grind_Linarith_Poly_eval_x3f_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_inconsistent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_inconsistent___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_eliminated(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_eliminated___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOccursOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOccursOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Grind_Linarith_Poly_updateOccs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "`grind linarith` internal error, unexpected constant polynomial"};
static const lean_object* l_Lean_Grind_Linarith_Poly_updateOccs___closed__0 = (const lean_object*)&l_Lean_Grind_Linarith_Poly_updateOccs___closed__0_value;
static lean_once_cell_t l_Lean_Grind_Linarith_Poly_updateOccs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_Linarith_Poly_updateOccs___closed__1;
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_updateOccs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_updateOccs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_findVarToSubst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_findVarToSubst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffsAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffsAux___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_div(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_div___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_pickVarToElim_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getZero(lean_object* v_a_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_){
_start:
{
lean_object* v___x_13_; 
v___x_13_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1_, v_a_2_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_);
if (lean_ptr_tag(v___x_13_) == 0)
{
lean_object* v_a_14_; lean_object* v___x_16_; uint8_t v_isShared_17_; uint8_t v_isSharedCheck_22_; 
v_a_14_ = lean_ctor_get(v___x_13_, 0);
v_isSharedCheck_22_ = !lean_is_exclusive(v___x_13_);
if (v_isSharedCheck_22_ == 0)
{
v___x_16_ = v___x_13_;
v_isShared_17_ = v_isSharedCheck_22_;
goto v_resetjp_15_;
}
else
{
lean_inc(v_a_14_);
lean_dec(v___x_13_);
v___x_16_ = lean_box(0);
v_isShared_17_ = v_isSharedCheck_22_;
goto v_resetjp_15_;
}
v_resetjp_15_:
{
lean_object* v_zero_18_; lean_object* v___x_20_; 
v_zero_18_ = lean_ctor_get(v_a_14_, 17);
lean_inc_ref(v_zero_18_);
lean_dec(v_a_14_);
if (v_isShared_17_ == 0)
{
lean_ctor_set(v___x_16_, 0, v_zero_18_);
v___x_20_ = v___x_16_;
goto v_reusejp_19_;
}
else
{
lean_object* v_reuseFailAlloc_21_; 
v_reuseFailAlloc_21_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_21_, 0, v_zero_18_);
v___x_20_ = v_reuseFailAlloc_21_;
goto v_reusejp_19_;
}
v_reusejp_19_:
{
return v___x_20_;
}
}
}
else
{
lean_object* v_a_23_; lean_object* v___x_25_; uint8_t v_isShared_26_; uint8_t v_isSharedCheck_30_; 
v_a_23_ = lean_ctor_get(v___x_13_, 0);
v_isSharedCheck_30_ = !lean_is_exclusive(v___x_13_);
if (v_isSharedCheck_30_ == 0)
{
v___x_25_ = v___x_13_;
v_isShared_26_ = v_isSharedCheck_30_;
goto v_resetjp_24_;
}
else
{
lean_inc(v_a_23_);
lean_dec(v___x_13_);
v___x_25_ = lean_box(0);
v_isShared_26_ = v_isSharedCheck_30_;
goto v_resetjp_24_;
}
v_resetjp_24_:
{
lean_object* v___x_28_; 
if (v_isShared_26_ == 0)
{
v___x_28_ = v___x_25_;
goto v_reusejp_27_;
}
else
{
lean_object* v_reuseFailAlloc_29_; 
v_reuseFailAlloc_29_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_29_, 0, v_a_23_);
v___x_28_ = v_reuseFailAlloc_29_;
goto v_reusejp_27_;
}
v_reusejp_27_:
{
return v___x_28_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getZero___boxed(lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_Lean_Meta_Grind_Arith_Linear_getZero(v_a_31_, v_a_32_, v_a_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_);
lean_dec(v_a_41_);
lean_dec_ref(v_a_40_);
lean_dec(v_a_39_);
lean_dec_ref(v_a_38_);
lean_dec(v_a_37_);
lean_dec_ref(v_a_36_);
lean_dec(v_a_35_);
lean_dec_ref(v_a_34_);
lean_dec(v_a_33_);
lean_dec(v_a_32_);
lean_dec(v_a_31_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOne(lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_44_, v_a_45_, v_a_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_);
if (lean_ptr_tag(v___x_56_) == 0)
{
lean_object* v_a_57_; lean_object* v___x_59_; uint8_t v_isShared_60_; uint8_t v_isSharedCheck_67_; 
v_a_57_ = lean_ctor_get(v___x_56_, 0);
v_isSharedCheck_67_ = !lean_is_exclusive(v___x_56_);
if (v_isSharedCheck_67_ == 0)
{
v___x_59_ = v___x_56_;
v_isShared_60_ = v_isSharedCheck_67_;
goto v_resetjp_58_;
}
else
{
lean_inc(v_a_57_);
lean_dec(v___x_56_);
v___x_59_ = lean_box(0);
v_isShared_60_ = v_isSharedCheck_67_;
goto v_resetjp_58_;
}
v_resetjp_58_:
{
lean_object* v_one_x3f_61_; 
v_one_x3f_61_ = lean_ctor_get(v_a_57_, 19);
lean_inc(v_one_x3f_61_);
lean_dec(v_a_57_);
if (lean_obj_tag(v_one_x3f_61_) == 1)
{
lean_object* v_val_62_; lean_object* v___x_64_; 
v_val_62_ = lean_ctor_get(v_one_x3f_61_, 0);
lean_inc(v_val_62_);
lean_dec_ref_known(v_one_x3f_61_, 1);
if (v_isShared_60_ == 0)
{
lean_ctor_set(v___x_59_, 0, v_val_62_);
v___x_64_ = v___x_59_;
goto v_reusejp_63_;
}
else
{
lean_object* v_reuseFailAlloc_65_; 
v_reuseFailAlloc_65_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_65_, 0, v_val_62_);
v___x_64_ = v_reuseFailAlloc_65_;
goto v_reusejp_63_;
}
v_reusejp_63_:
{
return v___x_64_;
}
}
else
{
lean_object* v___x_66_; 
lean_dec(v_one_x3f_61_);
lean_del_object(v___x_59_);
v___x_66_ = l_Lean_Meta_Grind_Arith_Linear_throwNotRing___redArg(v_a_51_, v_a_52_, v_a_53_, v_a_54_);
return v___x_66_;
}
}
}
else
{
lean_object* v_a_68_; lean_object* v___x_70_; uint8_t v_isShared_71_; uint8_t v_isSharedCheck_75_; 
v_a_68_ = lean_ctor_get(v___x_56_, 0);
v_isSharedCheck_75_ = !lean_is_exclusive(v___x_56_);
if (v_isSharedCheck_75_ == 0)
{
v___x_70_ = v___x_56_;
v_isShared_71_ = v_isSharedCheck_75_;
goto v_resetjp_69_;
}
else
{
lean_inc(v_a_68_);
lean_dec(v___x_56_);
v___x_70_ = lean_box(0);
v_isShared_71_ = v_isSharedCheck_75_;
goto v_resetjp_69_;
}
v_resetjp_69_:
{
lean_object* v___x_73_; 
if (v_isShared_71_ == 0)
{
v___x_73_ = v___x_70_;
goto v_reusejp_72_;
}
else
{
lean_object* v_reuseFailAlloc_74_; 
v_reuseFailAlloc_74_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_74_, 0, v_a_68_);
v___x_73_ = v_reuseFailAlloc_74_;
goto v_reusejp_72_;
}
v_reusejp_72_:
{
return v___x_73_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOne___boxed(lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_){
_start:
{
lean_object* v_res_88_; 
v_res_88_ = l_Lean_Meta_Grind_Arith_Linear_getOne(v_a_76_, v_a_77_, v_a_78_, v_a_79_, v_a_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_);
lean_dec(v_a_86_);
lean_dec_ref(v_a_85_);
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
lean_dec(v_a_82_);
lean_dec_ref(v_a_81_);
lean_dec(v_a_80_);
lean_dec_ref(v_a_79_);
lean_dec(v_a_78_);
lean_dec(v_a_77_);
lean_dec(v_a_76_);
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isCommRing(lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_){
_start:
{
lean_object* v___x_101_; 
v___x_101_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_);
if (lean_ptr_tag(v___x_101_) == 0)
{
lean_object* v_a_102_; lean_object* v___x_104_; uint8_t v_isShared_105_; uint8_t v_isSharedCheck_117_; 
v_a_102_ = lean_ctor_get(v___x_101_, 0);
v_isSharedCheck_117_ = !lean_is_exclusive(v___x_101_);
if (v_isSharedCheck_117_ == 0)
{
v___x_104_ = v___x_101_;
v_isShared_105_ = v_isSharedCheck_117_;
goto v_resetjp_103_;
}
else
{
lean_inc(v_a_102_);
lean_dec(v___x_101_);
v___x_104_ = lean_box(0);
v_isShared_105_ = v_isSharedCheck_117_;
goto v_resetjp_103_;
}
v_resetjp_103_:
{
lean_object* v_ringId_x3f_106_; 
v_ringId_x3f_106_ = lean_ctor_get(v_a_102_, 1);
lean_inc(v_ringId_x3f_106_);
lean_dec(v_a_102_);
if (!lean_is_scalar(v_ringId_x3f_106_))
{
uint8_t v___x_112_; lean_object* v___x_113_; lean_object* v___x_115_; 
lean_dec_ref_known(v_ringId_x3f_106_, 1);
v___x_112_ = 1;
v___x_113_ = lean_box(v___x_112_);
if (v_isShared_105_ == 0)
{
lean_ctor_set(v___x_104_, 0, v___x_113_);
v___x_115_ = v___x_104_;
goto v_reusejp_114_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v___x_113_);
v___x_115_ = v_reuseFailAlloc_116_;
goto v_reusejp_114_;
}
v_reusejp_114_:
{
return v___x_115_;
}
}
else
{
uint8_t v___x_107_; lean_object* v___x_108_; lean_object* v___x_110_; 
v___x_107_ = 0;
v___x_108_ = lean_box(v___x_107_);
if (v_isShared_105_ == 0)
{
lean_ctor_set(v___x_104_, 0, v___x_108_);
v___x_110_ = v___x_104_;
goto v_reusejp_109_;
}
else
{
lean_object* v_reuseFailAlloc_111_; 
v_reuseFailAlloc_111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_111_, 0, v___x_108_);
v___x_110_ = v_reuseFailAlloc_111_;
goto v_reusejp_109_;
}
v_reusejp_109_:
{
return v___x_110_;
}
}
}
}
else
{
lean_object* v_a_118_; lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_125_; 
v_a_118_ = lean_ctor_get(v___x_101_, 0);
v_isSharedCheck_125_ = !lean_is_exclusive(v___x_101_);
if (v_isSharedCheck_125_ == 0)
{
v___x_120_ = v___x_101_;
v_isShared_121_ = v_isSharedCheck_125_;
goto v_resetjp_119_;
}
else
{
lean_inc(v_a_118_);
lean_dec(v___x_101_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_125_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
lean_object* v___x_123_; 
if (v_isShared_121_ == 0)
{
v___x_123_ = v___x_120_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_124_, 0, v_a_118_);
v___x_123_ = v_reuseFailAlloc_124_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
return v___x_123_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isCommRing___boxed(lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_){
_start:
{
lean_object* v_res_138_; 
v_res_138_ = l_Lean_Meta_Grind_Arith_Linear_isCommRing(v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
lean_dec(v_a_136_);
lean_dec_ref(v_a_135_);
lean_dec(v_a_134_);
lean_dec_ref(v_a_133_);
lean_dec(v_a_132_);
lean_dec_ref(v_a_131_);
lean_dec(v_a_130_);
lean_dec_ref(v_a_129_);
lean_dec(v_a_128_);
lean_dec(v_a_127_);
lean_dec(v_a_126_);
return v_res_138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedCommRing(lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = l_Lean_Meta_Grind_Arith_Linear_isCommRing(v_a_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_, v_a_149_);
if (lean_ptr_tag(v___x_151_) == 0)
{
lean_object* v_a_152_; lean_object* v___x_153_; 
v_a_152_ = lean_ctor_get(v___x_151_, 0);
lean_inc(v_a_152_);
lean_dec_ref_known(v___x_151_, 1);
v___x_153_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_, v_a_149_);
if (lean_ptr_tag(v___x_153_) == 0)
{
uint8_t v___x_154_; 
v___x_154_ = lean_unbox(v_a_152_);
if (v___x_154_ == 0)
{
lean_object* v___x_156_; uint8_t v_isShared_157_; uint8_t v_isSharedCheck_161_; 
v_isSharedCheck_161_ = !lean_is_exclusive(v___x_153_);
if (v_isSharedCheck_161_ == 0)
{
lean_object* v_unused_162_; 
v_unused_162_ = lean_ctor_get(v___x_153_, 0);
lean_dec(v_unused_162_);
v___x_156_ = v___x_153_;
v_isShared_157_ = v_isSharedCheck_161_;
goto v_resetjp_155_;
}
else
{
lean_dec(v___x_153_);
v___x_156_ = lean_box(0);
v_isShared_157_ = v_isSharedCheck_161_;
goto v_resetjp_155_;
}
v_resetjp_155_:
{
lean_object* v___x_159_; 
if (v_isShared_157_ == 0)
{
lean_ctor_set(v___x_156_, 0, v_a_152_);
v___x_159_ = v___x_156_;
goto v_reusejp_158_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v_a_152_);
v___x_159_ = v_reuseFailAlloc_160_;
goto v_reusejp_158_;
}
v_reusejp_158_:
{
return v___x_159_;
}
}
}
else
{
lean_object* v_a_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_176_; 
v_a_163_ = lean_ctor_get(v___x_153_, 0);
v_isSharedCheck_176_ = !lean_is_exclusive(v___x_153_);
if (v_isSharedCheck_176_ == 0)
{
v___x_165_ = v___x_153_;
v_isShared_166_ = v_isSharedCheck_176_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_a_163_);
lean_dec(v___x_153_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_176_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
lean_object* v_orderedRingInst_x3f_167_; 
v_orderedRingInst_x3f_167_ = lean_ctor_get(v_a_163_, 14);
lean_inc(v_orderedRingInst_x3f_167_);
lean_dec(v_a_163_);
if (!lean_is_scalar(v_orderedRingInst_x3f_167_))
{
lean_object* v___x_174_; 
lean_dec_ref_known(v_orderedRingInst_x3f_167_, 1);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 0, v_a_152_);
v___x_174_ = v___x_165_;
goto v_reusejp_173_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v_a_152_);
v___x_174_ = v_reuseFailAlloc_175_;
goto v_reusejp_173_;
}
v_reusejp_173_:
{
return v___x_174_;
}
}
else
{
uint8_t v___x_168_; lean_object* v___x_169_; lean_object* v___x_171_; 
lean_dec(v_a_152_);
v___x_168_ = 0;
v___x_169_ = lean_box(v___x_168_);
if (v_isShared_166_ == 0)
{
lean_ctor_set(v___x_165_, 0, v___x_169_);
v___x_171_ = v___x_165_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v___x_169_);
v___x_171_ = v_reuseFailAlloc_172_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
return v___x_171_;
}
}
}
}
}
else
{
lean_object* v_a_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_184_; 
lean_dec(v_a_152_);
v_a_177_ = lean_ctor_get(v___x_153_, 0);
v_isSharedCheck_184_ = !lean_is_exclusive(v___x_153_);
if (v_isSharedCheck_184_ == 0)
{
v___x_179_ = v___x_153_;
v_isShared_180_ = v_isSharedCheck_184_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_a_177_);
lean_dec(v___x_153_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_184_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v___x_182_; 
if (v_isShared_180_ == 0)
{
v___x_182_ = v___x_179_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v_a_177_);
v___x_182_ = v_reuseFailAlloc_183_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
return v___x_182_;
}
}
}
}
else
{
return v___x_151_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedCommRing___boxed(lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l_Lean_Meta_Grind_Arith_Linear_isOrderedCommRing(v_a_185_, v_a_186_, v_a_187_, v_a_188_, v_a_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_);
lean_dec(v_a_195_);
lean_dec_ref(v_a_194_);
lean_dec(v_a_193_);
lean_dec_ref(v_a_192_);
lean_dec(v_a_191_);
lean_dec_ref(v_a_190_);
lean_dec(v_a_189_);
lean_dec_ref(v_a_188_);
lean_dec(v_a_187_);
lean_dec(v_a_186_);
lean_dec(v_a_185_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isLinearOrder(lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_){
_start:
{
lean_object* v___x_210_; 
v___x_210_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_198_, v_a_199_, v_a_200_, v_a_201_, v_a_202_, v_a_203_, v_a_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_);
if (lean_ptr_tag(v___x_210_) == 0)
{
lean_object* v_a_211_; lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_226_; 
v_a_211_ = lean_ctor_get(v___x_210_, 0);
v_isSharedCheck_226_ = !lean_is_exclusive(v___x_210_);
if (v_isSharedCheck_226_ == 0)
{
v___x_213_ = v___x_210_;
v_isShared_214_ = v_isSharedCheck_226_;
goto v_resetjp_212_;
}
else
{
lean_inc(v_a_211_);
lean_dec(v___x_210_);
v___x_213_ = lean_box(0);
v_isShared_214_ = v_isSharedCheck_226_;
goto v_resetjp_212_;
}
v_resetjp_212_:
{
lean_object* v_isLinearInst_x3f_215_; 
v_isLinearInst_x3f_215_ = lean_ctor_get(v_a_211_, 10);
lean_inc(v_isLinearInst_x3f_215_);
lean_dec(v_a_211_);
if (!lean_is_scalar(v_isLinearInst_x3f_215_))
{
uint8_t v___x_221_; lean_object* v___x_222_; lean_object* v___x_224_; 
lean_dec_ref_known(v_isLinearInst_x3f_215_, 1);
v___x_221_ = 1;
v___x_222_ = lean_box(v___x_221_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 0, v___x_222_);
v___x_224_ = v___x_213_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v___x_222_);
v___x_224_ = v_reuseFailAlloc_225_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
return v___x_224_;
}
}
else
{
uint8_t v___x_216_; lean_object* v___x_217_; lean_object* v___x_219_; 
v___x_216_ = 0;
v___x_217_ = lean_box(v___x_216_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 0, v___x_217_);
v___x_219_ = v___x_213_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v___x_217_);
v___x_219_ = v_reuseFailAlloc_220_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
return v___x_219_;
}
}
}
}
else
{
lean_object* v_a_227_; lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_234_; 
v_a_227_ = lean_ctor_get(v___x_210_, 0);
v_isSharedCheck_234_ = !lean_is_exclusive(v___x_210_);
if (v_isSharedCheck_234_ == 0)
{
v___x_229_ = v___x_210_;
v_isShared_230_ = v_isSharedCheck_234_;
goto v_resetjp_228_;
}
else
{
lean_inc(v_a_227_);
lean_dec(v___x_210_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_234_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v___x_232_; 
if (v_isShared_230_ == 0)
{
v___x_232_ = v___x_229_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v_a_227_);
v___x_232_ = v_reuseFailAlloc_233_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
return v___x_232_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isLinearOrder___boxed(lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_){
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l_Lean_Meta_Grind_Arith_Linear_isLinearOrder(v_a_235_, v_a_236_, v_a_237_, v_a_238_, v_a_239_, v_a_240_, v_a_241_, v_a_242_, v_a_243_, v_a_244_, v_a_245_);
lean_dec(v_a_245_);
lean_dec_ref(v_a_244_);
lean_dec(v_a_243_);
lean_dec_ref(v_a_242_);
lean_dec(v_a_241_);
lean_dec_ref(v_a_240_);
lean_dec(v_a_239_);
lean_dec_ref(v_a_238_);
lean_dec(v_a_237_);
lean_dec(v_a_236_);
lean_dec(v_a_235_);
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT(lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_){
_start:
{
lean_object* v___x_260_; 
v___x_260_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_248_, v_a_249_, v_a_250_, v_a_251_, v_a_252_, v_a_253_, v_a_254_, v_a_255_, v_a_256_, v_a_257_, v_a_258_);
if (lean_ptr_tag(v___x_260_) == 0)
{
lean_object* v_a_261_; lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_276_; 
v_a_261_ = lean_ctor_get(v___x_260_, 0);
v_isSharedCheck_276_ = !lean_is_exclusive(v___x_260_);
if (v_isSharedCheck_276_ == 0)
{
v___x_263_ = v___x_260_;
v_isShared_264_ = v_isSharedCheck_276_;
goto v_resetjp_262_;
}
else
{
lean_inc(v_a_261_);
lean_dec(v___x_260_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_276_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v_lawfulOrderLTInst_x3f_265_; 
v_lawfulOrderLTInst_x3f_265_ = lean_ctor_get(v_a_261_, 7);
lean_inc(v_lawfulOrderLTInst_x3f_265_);
lean_dec(v_a_261_);
if (!lean_is_scalar(v_lawfulOrderLTInst_x3f_265_))
{
uint8_t v___x_271_; lean_object* v___x_272_; lean_object* v___x_274_; 
lean_dec_ref_known(v_lawfulOrderLTInst_x3f_265_, 1);
v___x_271_ = 1;
v___x_272_ = lean_box(v___x_271_);
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 0, v___x_272_);
v___x_274_ = v___x_263_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_275_; 
v_reuseFailAlloc_275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_275_, 0, v___x_272_);
v___x_274_ = v_reuseFailAlloc_275_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
return v___x_274_;
}
}
else
{
uint8_t v___x_266_; lean_object* v___x_267_; lean_object* v___x_269_; 
v___x_266_ = 0;
v___x_267_ = lean_box(v___x_266_);
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 0, v___x_267_);
v___x_269_ = v___x_263_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v___x_267_);
v___x_269_ = v_reuseFailAlloc_270_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
return v___x_269_;
}
}
}
}
else
{
lean_object* v_a_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_284_; 
v_a_277_ = lean_ctor_get(v___x_260_, 0);
v_isSharedCheck_284_ = !lean_is_exclusive(v___x_260_);
if (v_isSharedCheck_284_ == 0)
{
v___x_279_ = v___x_260_;
v_isShared_280_ = v_isSharedCheck_284_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_a_277_);
lean_dec(v___x_260_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_284_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_282_; 
if (v_isShared_280_ == 0)
{
v___x_282_ = v___x_279_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v_a_277_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
return v___x_282_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT___boxed(lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_){
_start:
{
lean_object* v_res_297_; 
v_res_297_ = l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT(v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
lean_dec(v_a_295_);
lean_dec_ref(v_a_294_);
lean_dec(v_a_293_);
lean_dec_ref(v_a_292_);
lean_dec(v_a_291_);
lean_dec_ref(v_a_290_);
lean_dec(v_a_289_);
lean_dec_ref(v_a_288_);
lean_dec(v_a_287_);
lean_dec(v_a_286_);
lean_dec(v_a_285_);
return v_res_297_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors(lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_){
_start:
{
lean_object* v___x_310_; 
v___x_310_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_298_, v_a_299_, v_a_300_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_);
if (lean_ptr_tag(v___x_310_) == 0)
{
lean_object* v_a_311_; lean_object* v___x_313_; uint8_t v_isShared_314_; uint8_t v_isSharedCheck_326_; 
v_a_311_ = lean_ctor_get(v___x_310_, 0);
v_isSharedCheck_326_ = !lean_is_exclusive(v___x_310_);
if (v_isSharedCheck_326_ == 0)
{
v___x_313_ = v___x_310_;
v_isShared_314_ = v_isSharedCheck_326_;
goto v_resetjp_312_;
}
else
{
lean_inc(v_a_311_);
lean_dec(v___x_310_);
v___x_313_ = lean_box(0);
v_isShared_314_ = v_isSharedCheck_326_;
goto v_resetjp_312_;
}
v_resetjp_312_:
{
lean_object* v_noNatDivInst_x3f_315_; 
v_noNatDivInst_x3f_315_ = lean_ctor_get(v_a_311_, 11);
lean_inc(v_noNatDivInst_x3f_315_);
lean_dec(v_a_311_);
if (!lean_is_scalar(v_noNatDivInst_x3f_315_))
{
uint8_t v___x_321_; lean_object* v___x_322_; lean_object* v___x_324_; 
lean_dec_ref_known(v_noNatDivInst_x3f_315_, 1);
v___x_321_ = 1;
v___x_322_ = lean_box(v___x_321_);
if (v_isShared_314_ == 0)
{
lean_ctor_set(v___x_313_, 0, v___x_322_);
v___x_324_ = v___x_313_;
goto v_reusejp_323_;
}
else
{
lean_object* v_reuseFailAlloc_325_; 
v_reuseFailAlloc_325_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_325_, 0, v___x_322_);
v___x_324_ = v_reuseFailAlloc_325_;
goto v_reusejp_323_;
}
v_reusejp_323_:
{
return v___x_324_;
}
}
else
{
uint8_t v___x_316_; lean_object* v___x_317_; lean_object* v___x_319_; 
v___x_316_ = 0;
v___x_317_ = lean_box(v___x_316_);
if (v_isShared_314_ == 0)
{
lean_ctor_set(v___x_313_, 0, v___x_317_);
v___x_319_ = v___x_313_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v___x_317_);
v___x_319_ = v_reuseFailAlloc_320_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
return v___x_319_;
}
}
}
}
else
{
lean_object* v_a_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_334_; 
v_a_327_ = lean_ctor_get(v___x_310_, 0);
v_isSharedCheck_334_ = !lean_is_exclusive(v___x_310_);
if (v_isSharedCheck_334_ == 0)
{
v___x_329_ = v___x_310_;
v_isShared_330_ = v_isSharedCheck_334_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_a_327_);
lean_dec(v___x_310_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_334_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_332_; 
if (v_isShared_330_ == 0)
{
v___x_332_ = v___x_329_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v_a_327_);
v___x_332_ = v_reuseFailAlloc_333_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
return v___x_332_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors___boxed(lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors(v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_);
lean_dec(v_a_345_);
lean_dec_ref(v_a_344_);
lean_dec(v_a_343_);
lean_dec_ref(v_a_342_);
lean_dec(v_a_341_);
lean_dec_ref(v_a_340_);
lean_dec(v_a_339_);
lean_dec_ref(v_a_338_);
lean_dec(v_a_337_);
lean_dec(v_a_336_);
lean_dec(v_a_335_);
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_348_, lean_object* v_vals_349_, lean_object* v_k_350_, lean_object* v_miss_351_, size_t v_i_352_){
_start:
{
size_t v___x_353_; uint8_t v___x_354_; 
v___x_353_ = lean_array_size(v_keys_348_);
v___x_354_ = lean_usize_dec_lt(v_i_352_, v___x_353_);
if (v___x_354_ == 0)
{
lean_inc(v_miss_351_);
return v_miss_351_;
}
else
{
lean_object* v_key_355_; size_t v___x_356_; size_t v___x_357_; uint8_t v___x_358_; 
v_key_355_ = lean_array_uget_borrowed(v_keys_348_, v_i_352_);
v___x_356_ = lean_ptr_addr(v_k_350_);
v___x_357_ = lean_ptr_addr(v_key_355_);
v___x_358_ = lean_usize_dec_eq(v___x_356_, v___x_357_);
if (v___x_358_ == 0)
{
size_t v___x_359_; size_t v___x_360_; 
v___x_359_ = ((size_t)1ULL);
v___x_360_ = lean_usize_add(v_i_352_, v___x_359_);
v_i_352_ = v___x_360_;
goto _start;
}
else
{
lean_object* v___x_362_; lean_object* v___x_363_; 
v___x_362_ = lean_array_uget_borrowed(v_vals_349_, v_i_352_);
lean_inc(v___x_362_);
v___x_363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_363_, 0, v___x_362_);
return v___x_363_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_364_, lean_object* v_vals_365_, lean_object* v_k_366_, lean_object* v_miss_367_, lean_object* v_i_368_){
_start:
{
size_t v_i_boxed_369_; lean_object* v_res_370_; 
v_i_boxed_369_ = lean_unbox_usize(v_i_368_);
lean_dec(v_i_368_);
v_res_370_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_364_, v_vals_365_, v_k_366_, v_miss_367_, v_i_boxed_369_);
lean_dec(v_miss_367_);
lean_dec_ref(v_k_366_);
lean_dec_ref(v_vals_365_);
lean_dec_ref(v_keys_364_);
return v_res_370_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg(lean_object* v_x_371_, size_t v_x_372_, lean_object* v_x_373_){
_start:
{
if (lean_ptr_tag(v_x_371_) == 0)
{
lean_object* v_es_374_; lean_object* v___x_375_; size_t v___x_376_; size_t v___x_377_; lean_object* v_j_378_; lean_object* v___x_379_; 
v_es_374_ = lean_ctor_get(v_x_371_, 0);
v___x_375_ = lean_box(2);
v___x_376_ = ((size_t)31ULL);
v___x_377_ = lean_usize_land(v_x_372_, v___x_376_);
v_j_378_ = lean_usize_to_nat(v___x_377_);
v___x_379_ = lean_array_get_borrowed(v___x_375_, v_es_374_, v_j_378_);
lean_dec(v_j_378_);
switch(lean_obj_tag(v___x_379_))
{
case 0:
{
lean_object* v_key_380_; lean_object* v_val_381_; size_t v___x_382_; size_t v___x_383_; uint8_t v___x_384_; 
v_key_380_ = lean_ctor_get(v___x_379_, 0);
v_val_381_ = lean_ctor_get(v___x_379_, 1);
v___x_382_ = lean_ptr_addr(v_x_373_);
v___x_383_ = lean_ptr_addr(v_key_380_);
v___x_384_ = lean_usize_dec_eq(v___x_382_, v___x_383_);
if (v___x_384_ == 0)
{
lean_object* v___x_385_; 
v___x_385_ = lean_box(0);
return v___x_385_;
}
else
{
lean_object* v___x_386_; 
lean_inc(v_val_381_);
v___x_386_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_386_, 0, v_val_381_);
return v___x_386_;
}
}
case 1:
{
lean_object* v_node_387_; size_t v___x_388_; size_t v___x_389_; 
v_node_387_ = lean_ctor_get(v___x_379_, 0);
v___x_388_ = ((size_t)5ULL);
v___x_389_ = lean_usize_shift_right(v_x_372_, v___x_388_);
v_x_371_ = v_node_387_;
v_x_372_ = v___x_389_;
goto _start;
}
case 2:
{
lean_object* v___x_391_; 
v___x_391_ = lean_box(0);
return v___x_391_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_392_; lean_object* v_vs_393_; lean_object* v___x_394_; size_t v_i_395_; lean_object* v___x_396_; 
v_ks_392_ = lean_ctor_get(v_x_371_, 0);
v_vs_393_ = lean_ctor_get(v_x_371_, 1);
v___x_394_ = lean_box(0);
v_i_395_ = ((size_t)0ULL);
v___x_396_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(v_ks_392_, v_vs_393_, v_x_373_, v___x_394_, v_i_395_);
return v___x_396_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_397_, lean_object* v_x_398_, lean_object* v_x_399_){
_start:
{
size_t v_x_672__boxed_400_; lean_object* v_res_401_; 
v_x_672__boxed_400_ = lean_unbox_usize(v_x_398_);
lean_dec(v_x_398_);
v_res_401_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg(v_x_397_, v_x_672__boxed_400_, v_x_399_);
lean_dec_ref(v_x_399_);
lean_dec_ref(v_x_397_);
return v_res_401_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg(lean_object* v_x_402_, lean_object* v_x_403_){
_start:
{
size_t v___x_404_; size_t v___x_405_; size_t v___x_406_; uint64_t v___x_407_; size_t v___x_408_; lean_object* v___x_409_; 
v___x_404_ = lean_ptr_addr(v_x_403_);
v___x_405_ = ((size_t)3ULL);
v___x_406_ = lean_usize_shift_right(v___x_404_, v___x_405_);
v___x_407_ = lean_usize_to_uint64(v___x_406_);
v___x_408_ = lean_uint64_to_usize(v___x_407_);
v___x_409_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg(v_x_402_, v___x_408_, v_x_403_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg___boxed(lean_object* v_x_410_, lean_object* v_x_411_){
_start:
{
lean_object* v_res_412_; 
v_res_412_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg(v_x_410_, v_x_411_);
lean_dec_ref(v_x_411_);
lean_dec_ref(v_x_410_);
return v_res_412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(lean_object* v_e_413_, lean_object* v_a_414_, lean_object* v_a_415_){
_start:
{
lean_object* v___x_417_; 
v___x_417_ = l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(v_a_414_, v_a_415_);
if (lean_ptr_tag(v___x_417_) == 0)
{
lean_object* v_a_418_; lean_object* v___x_420_; uint8_t v_isShared_421_; uint8_t v_isSharedCheck_427_; 
v_a_418_ = lean_ctor_get(v___x_417_, 0);
v_isSharedCheck_427_ = !lean_is_exclusive(v___x_417_);
if (v_isSharedCheck_427_ == 0)
{
v___x_420_ = v___x_417_;
v_isShared_421_ = v_isSharedCheck_427_;
goto v_resetjp_419_;
}
else
{
lean_inc(v_a_418_);
lean_dec(v___x_417_);
v___x_420_ = lean_box(0);
v_isShared_421_ = v_isSharedCheck_427_;
goto v_resetjp_419_;
}
v_resetjp_419_:
{
lean_object* v_exprToStructId_422_; lean_object* v___x_423_; lean_object* v___x_425_; 
v_exprToStructId_422_ = lean_ctor_get(v_a_418_, 2);
lean_inc_ref(v_exprToStructId_422_);
lean_dec(v_a_418_);
v___x_423_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg(v_exprToStructId_422_, v_e_413_);
lean_dec_ref(v_exprToStructId_422_);
if (v_isShared_421_ == 0)
{
lean_ctor_set(v___x_420_, 0, v___x_423_);
v___x_425_ = v___x_420_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v___x_423_);
v___x_425_ = v_reuseFailAlloc_426_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
return v___x_425_;
}
}
}
else
{
lean_object* v_a_428_; lean_object* v___x_430_; uint8_t v_isShared_431_; uint8_t v_isSharedCheck_435_; 
v_a_428_ = lean_ctor_get(v___x_417_, 0);
v_isSharedCheck_435_ = !lean_is_exclusive(v___x_417_);
if (v_isSharedCheck_435_ == 0)
{
v___x_430_ = v___x_417_;
v_isShared_431_ = v_isSharedCheck_435_;
goto v_resetjp_429_;
}
else
{
lean_inc(v_a_428_);
lean_dec(v___x_417_);
v___x_430_ = lean_box(0);
v_isShared_431_ = v_isSharedCheck_435_;
goto v_resetjp_429_;
}
v_resetjp_429_:
{
lean_object* v___x_433_; 
if (v_isShared_431_ == 0)
{
v___x_433_ = v___x_430_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_434_; 
v_reuseFailAlloc_434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_434_, 0, v_a_428_);
v___x_433_ = v_reuseFailAlloc_434_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
return v___x_433_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg___boxed(lean_object* v_e_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_){
_start:
{
lean_object* v_res_440_; 
v_res_440_ = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_e_436_, v_a_437_, v_a_438_);
lean_dec_ref(v_a_438_);
lean_dec(v_a_437_);
lean_dec_ref(v_e_436_);
return v_res_440_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f(lean_object* v_e_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_){
_start:
{
lean_object* v___x_453_; 
v___x_453_ = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_e_441_, v_a_442_, v_a_450_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___boxed(lean_object* v_e_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_){
_start:
{
lean_object* v_res_466_; 
v_res_466_ = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f(v_e_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_, v_a_464_);
lean_dec(v_a_464_);
lean_dec_ref(v_a_463_);
lean_dec(v_a_462_);
lean_dec_ref(v_a_461_);
lean_dec(v_a_460_);
lean_dec_ref(v_a_459_);
lean_dec(v_a_458_);
lean_dec_ref(v_a_457_);
lean_dec(v_a_456_);
lean_dec(v_a_455_);
lean_dec_ref(v_e_454_);
return v_res_466_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0(lean_object* v_00_u03b2_467_, lean_object* v_x_468_, lean_object* v_x_469_){
_start:
{
lean_object* v___x_470_; 
v___x_470_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg(v_x_468_, v_x_469_);
return v___x_470_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___boxed(lean_object* v_00_u03b2_471_, lean_object* v_x_472_, lean_object* v_x_473_){
_start:
{
lean_object* v_res_474_; 
v_res_474_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0(v_00_u03b2_471_, v_x_472_, v_x_473_);
lean_dec_ref(v_x_473_);
lean_dec_ref(v_x_472_);
return v_res_474_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0(lean_object* v_00_u03b2_475_, lean_object* v_x_476_, size_t v_x_477_, lean_object* v_x_478_){
_start:
{
lean_object* v___x_479_; 
v___x_479_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg(v_x_476_, v_x_477_, v_x_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_480_, lean_object* v_x_481_, lean_object* v_x_482_, lean_object* v_x_483_){
_start:
{
size_t v_x_793__boxed_484_; lean_object* v_res_485_; 
v_x_793__boxed_484_ = lean_unbox_usize(v_x_482_);
lean_dec(v_x_482_);
v_res_485_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0(v_00_u03b2_480_, v_x_481_, v_x_793__boxed_484_, v_x_483_);
lean_dec_ref(v_x_483_);
lean_dec_ref(v_x_481_);
return v_res_485_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_486_, lean_object* v_keys_487_, lean_object* v_vals_488_, lean_object* v_heq_489_, lean_object* v_k_490_, lean_object* v_miss_491_, size_t v_i_492_){
_start:
{
lean_object* v___x_493_; 
v___x_493_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_487_, v_vals_488_, v_k_490_, v_miss_491_, v_i_492_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_494_, lean_object* v_keys_495_, lean_object* v_vals_496_, lean_object* v_heq_497_, lean_object* v_k_498_, lean_object* v_miss_499_, lean_object* v_i_500_){
_start:
{
size_t v_i_boxed_501_; lean_object* v_res_502_; 
v_i_boxed_501_ = lean_unbox_usize(v_i_500_);
lean_dec(v_i_500_);
v_res_502_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1(v_00_u03b2_494_, v_keys_495_, v_vals_496_, v_heq_497_, v_k_498_, v_miss_499_, v_i_boxed_501_);
lean_dec(v_miss_499_);
lean_dec_ref(v_k_498_);
lean_dec_ref(v_vals_496_);
lean_dec_ref(v_keys_495_);
return v_res_502_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_503_, lean_object* v_x_504_, lean_object* v_x_505_, lean_object* v_x_506_){
_start:
{
lean_object* v_ks_507_; lean_object* v_vs_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_534_; 
v_ks_507_ = lean_ctor_get(v_x_503_, 0);
v_vs_508_ = lean_ctor_get(v_x_503_, 1);
v_isSharedCheck_534_ = !lean_is_exclusive(v_x_503_);
if (v_isSharedCheck_534_ == 0)
{
v___x_510_ = v_x_503_;
v_isShared_511_ = v_isSharedCheck_534_;
goto v_resetjp_509_;
}
else
{
lean_inc(v_vs_508_);
lean_inc(v_ks_507_);
lean_dec(v_x_503_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_534_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_512_; uint8_t v___x_513_; 
v___x_512_ = lean_array_get_size(v_ks_507_);
v___x_513_ = lean_nat_dec_lt(v_x_504_, v___x_512_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_517_; 
lean_dec(v_x_504_);
v___x_514_ = lean_array_push(v_ks_507_, v_x_505_);
v___x_515_ = lean_array_push(v_vs_508_, v_x_506_);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 1, v___x_515_);
lean_ctor_set(v___x_510_, 0, v___x_514_);
v___x_517_ = v___x_510_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v___x_514_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v___x_515_);
v___x_517_ = v_reuseFailAlloc_518_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
return v___x_517_;
}
}
else
{
lean_object* v_k_x27_519_; size_t v___x_520_; size_t v___x_521_; uint8_t v___x_522_; 
v_k_x27_519_ = lean_array_fget_borrowed(v_ks_507_, v_x_504_);
v___x_520_ = lean_ptr_addr(v_x_505_);
v___x_521_ = lean_ptr_addr(v_k_x27_519_);
v___x_522_ = lean_usize_dec_eq(v___x_520_, v___x_521_);
if (v___x_522_ == 0)
{
lean_object* v___x_524_; 
if (v_isShared_511_ == 0)
{
v___x_524_ = v___x_510_;
goto v_reusejp_523_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v_ks_507_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v_vs_508_);
v___x_524_ = v_reuseFailAlloc_528_;
goto v_reusejp_523_;
}
v_reusejp_523_:
{
lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_525_ = lean_unsigned_to_nat(1u);
v___x_526_ = lean_nat_add(v_x_504_, v___x_525_);
lean_dec(v_x_504_);
v_x_503_ = v___x_524_;
v_x_504_ = v___x_526_;
goto _start;
}
}
else
{
lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_532_; 
v___x_529_ = lean_array_fset(v_ks_507_, v_x_504_, v_x_505_);
v___x_530_ = lean_array_fset(v_vs_508_, v_x_504_, v_x_506_);
lean_dec(v_x_504_);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 1, v___x_530_);
lean_ctor_set(v___x_510_, 0, v___x_529_);
v___x_532_ = v___x_510_;
goto v_reusejp_531_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v___x_529_);
lean_ctor_set(v_reuseFailAlloc_533_, 1, v___x_530_);
v___x_532_ = v_reuseFailAlloc_533_;
goto v_reusejp_531_;
}
v_reusejp_531_:
{
return v___x_532_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1___redArg(lean_object* v_n_535_, lean_object* v_k_536_, lean_object* v_v_537_){
_start:
{
lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_538_ = lean_unsigned_to_nat(0u);
v___x_539_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2___redArg(v_n_535_, v___x_538_, v_k_536_, v_v_537_);
return v___x_539_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_540_; 
v___x_540_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_540_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(lean_object* v_x_541_, size_t v_x_542_, size_t v_x_543_, lean_object* v_x_544_, lean_object* v_x_545_){
_start:
{
if (lean_ptr_tag(v_x_541_) == 0)
{
lean_object* v_es_546_; size_t v___x_547_; size_t v___x_548_; lean_object* v_j_549_; lean_object* v___x_550_; uint8_t v___x_551_; 
v_es_546_ = lean_ctor_get(v_x_541_, 0);
v___x_547_ = ((size_t)31ULL);
v___x_548_ = lean_usize_land(v_x_542_, v___x_547_);
v_j_549_ = lean_usize_to_nat(v___x_548_);
v___x_550_ = lean_array_get_size(v_es_546_);
v___x_551_ = lean_nat_dec_lt(v_j_549_, v___x_550_);
if (v___x_551_ == 0)
{
lean_dec(v_j_549_);
lean_dec(v_x_545_);
lean_dec_ref(v_x_544_);
return v_x_541_;
}
else
{
lean_object* v___x_553_; uint8_t v_isShared_554_; uint8_t v_isSharedCheck_593_; 
lean_inc_ref(v_es_546_);
v_isSharedCheck_593_ = !lean_is_exclusive(v_x_541_);
if (v_isSharedCheck_593_ == 0)
{
lean_object* v_unused_594_; 
v_unused_594_ = lean_ctor_get(v_x_541_, 0);
lean_dec(v_unused_594_);
v___x_553_ = v_x_541_;
v_isShared_554_ = v_isSharedCheck_593_;
goto v_resetjp_552_;
}
else
{
lean_dec(v_x_541_);
v___x_553_ = lean_box(0);
v_isShared_554_ = v_isSharedCheck_593_;
goto v_resetjp_552_;
}
v_resetjp_552_:
{
lean_object* v_xs_555_; lean_object* v_v_556_; lean_object* v___x_557_; lean_object* v_xs_x27_558_; lean_object* v___y_560_; 
v_xs_555_ = lean_ensure_exclusive_array(v_es_546_);
v_v_556_ = lean_array_fget_borrowed(v_xs_555_, v_j_549_);
v___x_557_ = lean_box(0);
v_xs_x27_558_ = lean_array_fset_exclusive_no_dec(v_xs_555_, v_j_549_, v___x_557_);
switch(lean_obj_tag(v_v_556_))
{
case 0:
{
lean_object* v_key_565_; lean_object* v_val_566_; lean_object* v___x_568_; uint8_t v_isShared_569_; uint8_t v_isSharedCheck_578_; 
v_key_565_ = lean_ctor_get(v_v_556_, 0);
v_val_566_ = lean_ctor_get(v_v_556_, 1);
v_isSharedCheck_578_ = !lean_is_exclusive(v_v_556_);
if (v_isSharedCheck_578_ == 0)
{
v___x_568_ = v_v_556_;
v_isShared_569_ = v_isSharedCheck_578_;
goto v_resetjp_567_;
}
else
{
lean_inc(v_val_566_);
lean_inc(v_key_565_);
lean_dec(v_v_556_);
v___x_568_ = lean_box(0);
v_isShared_569_ = v_isSharedCheck_578_;
goto v_resetjp_567_;
}
v_resetjp_567_:
{
size_t v___x_570_; size_t v___x_571_; uint8_t v___x_572_; 
v___x_570_ = lean_ptr_addr(v_x_544_);
v___x_571_ = lean_ptr_addr(v_key_565_);
v___x_572_ = lean_usize_dec_eq(v___x_570_, v___x_571_);
if (v___x_572_ == 0)
{
lean_object* v___x_573_; lean_object* v___x_574_; 
lean_del_object(v___x_568_);
v___x_573_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_565_, v_val_566_, v_x_544_, v_x_545_);
v___x_574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_574_, 0, v___x_573_);
v___y_560_ = v___x_574_;
goto v___jp_559_;
}
else
{
lean_object* v___x_576_; 
lean_dec(v_val_566_);
lean_dec(v_key_565_);
if (v_isShared_569_ == 0)
{
lean_ctor_set(v___x_568_, 1, v_x_545_);
lean_ctor_set(v___x_568_, 0, v_x_544_);
v___x_576_ = v___x_568_;
goto v_reusejp_575_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v_x_544_);
lean_ctor_set(v_reuseFailAlloc_577_, 1, v_x_545_);
v___x_576_ = v_reuseFailAlloc_577_;
goto v_reusejp_575_;
}
v_reusejp_575_:
{
v___y_560_ = v___x_576_;
goto v___jp_559_;
}
}
}
}
case 1:
{
lean_object* v_node_579_; lean_object* v___x_581_; uint8_t v_isShared_582_; uint8_t v_isSharedCheck_591_; 
v_node_579_ = lean_ctor_get(v_v_556_, 0);
v_isSharedCheck_591_ = !lean_is_exclusive(v_v_556_);
if (v_isSharedCheck_591_ == 0)
{
v___x_581_ = v_v_556_;
v_isShared_582_ = v_isSharedCheck_591_;
goto v_resetjp_580_;
}
else
{
lean_inc(v_node_579_);
lean_dec(v_v_556_);
v___x_581_ = lean_box(0);
v_isShared_582_ = v_isSharedCheck_591_;
goto v_resetjp_580_;
}
v_resetjp_580_:
{
size_t v___x_583_; size_t v___x_584_; size_t v___x_585_; size_t v___x_586_; lean_object* v___x_587_; lean_object* v___x_589_; 
v___x_583_ = ((size_t)5ULL);
v___x_584_ = lean_usize_shift_right(v_x_542_, v___x_583_);
v___x_585_ = ((size_t)1ULL);
v___x_586_ = lean_usize_add(v_x_543_, v___x_585_);
v___x_587_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_node_579_, v___x_584_, v___x_586_, v_x_544_, v_x_545_);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 0, v___x_587_);
v___x_589_ = v___x_581_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v___x_587_);
v___x_589_ = v_reuseFailAlloc_590_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
v___y_560_ = v___x_589_;
goto v___jp_559_;
}
}
}
case 2:
{
lean_object* v___x_592_; 
v___x_592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_592_, 0, v_x_544_);
lean_ctor_set(v___x_592_, 1, v_x_545_);
v___y_560_ = v___x_592_;
goto v___jp_559_;
}
default: LEAN_UNREACHABLE();
}
v___jp_559_:
{
lean_object* v___x_561_; lean_object* v___x_563_; 
v___x_561_ = lean_array_fset(v_xs_x27_558_, v_j_549_, v___y_560_);
lean_dec(v_j_549_);
if (v_isShared_554_ == 0)
{
lean_ctor_set(v___x_553_, 0, v___x_561_);
v___x_563_ = v___x_553_;
goto v_reusejp_562_;
}
else
{
lean_object* v_reuseFailAlloc_564_; 
v_reuseFailAlloc_564_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_564_, 0, v___x_561_);
v___x_563_ = v_reuseFailAlloc_564_;
goto v_reusejp_562_;
}
v_reusejp_562_:
{
return v___x_563_;
}
}
}
}
}
else
{
lean_object* v_ks_595_; lean_object* v_vs_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_614_; 
v_ks_595_ = lean_ctor_get(v_x_541_, 0);
v_vs_596_ = lean_ctor_get(v_x_541_, 1);
v_isSharedCheck_614_ = !lean_is_exclusive(v_x_541_);
if (v_isSharedCheck_614_ == 0)
{
v___x_598_ = v_x_541_;
v_isShared_599_ = v_isSharedCheck_614_;
goto v_resetjp_597_;
}
else
{
lean_inc(v_vs_596_);
lean_inc(v_ks_595_);
lean_dec(v_x_541_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_614_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v___x_601_; 
if (v_isShared_599_ == 0)
{
v___x_601_ = v___x_598_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_613_; 
v_reuseFailAlloc_613_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_613_, 0, v_ks_595_);
lean_ctor_set(v_reuseFailAlloc_613_, 1, v_vs_596_);
v___x_601_ = v_reuseFailAlloc_613_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
lean_object* v_newNode_602_; size_t v___x_603_; uint8_t v___x_604_; 
v_newNode_602_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1___redArg(v___x_601_, v_x_544_, v_x_545_);
v___x_603_ = ((size_t)7ULL);
v___x_604_ = lean_usize_dec_le(v___x_603_, v_x_543_);
if (v___x_604_ == 0)
{
lean_object* v___x_605_; lean_object* v___x_606_; uint8_t v___x_607_; 
v___x_605_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_602_);
v___x_606_ = lean_unsigned_to_nat(4u);
v___x_607_ = lean_nat_dec_lt(v___x_605_, v___x_606_);
lean_dec(v___x_605_);
if (v___x_607_ == 0)
{
lean_object* v_ks_608_; lean_object* v_vs_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; 
v_ks_608_ = lean_ctor_get(v_newNode_602_, 0);
lean_inc_ref(v_ks_608_);
v_vs_609_ = lean_ctor_get(v_newNode_602_, 1);
lean_inc_ref(v_vs_609_);
lean_dec_ref(v_newNode_602_);
v___x_610_ = lean_unsigned_to_nat(0u);
v___x_611_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0);
v___x_612_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg(v_x_543_, v_ks_608_, v_vs_609_, v___x_610_, v___x_611_);
lean_dec_ref(v_vs_609_);
lean_dec_ref(v_ks_608_);
return v___x_612_;
}
else
{
return v_newNode_602_;
}
}
else
{
return v_newNode_602_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg(size_t v_depth_615_, lean_object* v_keys_616_, lean_object* v_vals_617_, lean_object* v_i_618_, lean_object* v_entries_619_){
_start:
{
lean_object* v___x_620_; uint8_t v___x_621_; 
v___x_620_ = lean_array_get_size(v_keys_616_);
v___x_621_ = lean_nat_dec_lt(v_i_618_, v___x_620_);
if (v___x_621_ == 0)
{
lean_dec(v_i_618_);
return v_entries_619_;
}
else
{
lean_object* v_k_622_; lean_object* v_v_623_; size_t v___x_624_; size_t v___x_625_; size_t v___x_626_; uint64_t v___x_627_; size_t v_h_628_; size_t v___x_629_; lean_object* v___x_630_; size_t v___x_631_; size_t v___x_632_; size_t v___x_633_; size_t v_h_634_; lean_object* v___x_635_; lean_object* v___x_636_; 
v_k_622_ = lean_array_fget_borrowed(v_keys_616_, v_i_618_);
v_v_623_ = lean_array_fget_borrowed(v_vals_617_, v_i_618_);
v___x_624_ = lean_ptr_addr(v_k_622_);
v___x_625_ = ((size_t)3ULL);
v___x_626_ = lean_usize_shift_right(v___x_624_, v___x_625_);
v___x_627_ = lean_usize_to_uint64(v___x_626_);
v_h_628_ = lean_uint64_to_usize(v___x_627_);
v___x_629_ = ((size_t)5ULL);
v___x_630_ = lean_unsigned_to_nat(1u);
v___x_631_ = ((size_t)1ULL);
v___x_632_ = lean_usize_sub(v_depth_615_, v___x_631_);
v___x_633_ = lean_usize_mul(v___x_629_, v___x_632_);
v_h_634_ = lean_usize_shift_right(v_h_628_, v___x_633_);
v___x_635_ = lean_nat_add(v_i_618_, v___x_630_);
lean_dec(v_i_618_);
lean_inc(v_v_623_);
lean_inc(v_k_622_);
v___x_636_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_entries_619_, v_h_634_, v_depth_615_, v_k_622_, v_v_623_);
v_i_618_ = v___x_635_;
v_entries_619_ = v___x_636_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_638_, lean_object* v_keys_639_, lean_object* v_vals_640_, lean_object* v_i_641_, lean_object* v_entries_642_){
_start:
{
size_t v_depth_boxed_643_; lean_object* v_res_644_; 
v_depth_boxed_643_ = lean_unbox_usize(v_depth_638_);
lean_dec(v_depth_638_);
v_res_644_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg(v_depth_boxed_643_, v_keys_639_, v_vals_640_, v_i_641_, v_entries_642_);
lean_dec_ref(v_vals_640_);
lean_dec_ref(v_keys_639_);
return v_res_644_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___boxed(lean_object* v_x_645_, lean_object* v_x_646_, lean_object* v_x_647_, lean_object* v_x_648_, lean_object* v_x_649_){
_start:
{
size_t v_x_6080__boxed_650_; size_t v_x_6081__boxed_651_; lean_object* v_res_652_; 
v_x_6080__boxed_650_ = lean_unbox_usize(v_x_646_);
lean_dec(v_x_646_);
v_x_6081__boxed_651_ = lean_unbox_usize(v_x_647_);
lean_dec(v_x_647_);
v_res_652_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_x_645_, v_x_6080__boxed_650_, v_x_6081__boxed_651_, v_x_648_, v_x_649_);
return v_res_652_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0___redArg(lean_object* v_x_653_, lean_object* v_x_654_, lean_object* v_x_655_){
_start:
{
size_t v___x_656_; size_t v___x_657_; size_t v___x_658_; uint64_t v___x_659_; size_t v___x_660_; size_t v___x_661_; lean_object* v___x_662_; 
v___x_656_ = lean_ptr_addr(v_x_654_);
v___x_657_ = ((size_t)3ULL);
v___x_658_ = lean_usize_shift_right(v___x_656_, v___x_657_);
v___x_659_ = lean_usize_to_uint64(v___x_658_);
v___x_660_ = lean_uint64_to_usize(v___x_659_);
v___x_661_ = ((size_t)1ULL);
v___x_662_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_x_653_, v___x_660_, v___x_661_, v_x_654_, v_x_655_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0(lean_object* v_e_663_, lean_object* v_a_664_, lean_object* v_s_665_){
_start:
{
lean_object* v_structs_666_; lean_object* v_typeIdOf_667_; lean_object* v_exprToStructId_668_; lean_object* v_exprToStructIdEntries_669_; lean_object* v_forbiddenNatModules_670_; lean_object* v_natStructs_671_; lean_object* v_natTypeIdOf_672_; lean_object* v_exprToNatStructId_673_; lean_object* v___x_675_; uint8_t v_isShared_676_; uint8_t v_isSharedCheck_683_; 
v_structs_666_ = lean_ctor_get(v_s_665_, 0);
v_typeIdOf_667_ = lean_ctor_get(v_s_665_, 1);
v_exprToStructId_668_ = lean_ctor_get(v_s_665_, 2);
v_exprToStructIdEntries_669_ = lean_ctor_get(v_s_665_, 3);
v_forbiddenNatModules_670_ = lean_ctor_get(v_s_665_, 4);
v_natStructs_671_ = lean_ctor_get(v_s_665_, 5);
v_natTypeIdOf_672_ = lean_ctor_get(v_s_665_, 6);
v_exprToNatStructId_673_ = lean_ctor_get(v_s_665_, 7);
v_isSharedCheck_683_ = !lean_is_exclusive(v_s_665_);
if (v_isSharedCheck_683_ == 0)
{
v___x_675_ = v_s_665_;
v_isShared_676_ = v_isSharedCheck_683_;
goto v_resetjp_674_;
}
else
{
lean_inc(v_exprToNatStructId_673_);
lean_inc(v_natTypeIdOf_672_);
lean_inc(v_natStructs_671_);
lean_inc(v_forbiddenNatModules_670_);
lean_inc(v_exprToStructIdEntries_669_);
lean_inc(v_exprToStructId_668_);
lean_inc(v_typeIdOf_667_);
lean_inc(v_structs_666_);
lean_dec(v_s_665_);
v___x_675_ = lean_box(0);
v_isShared_676_ = v_isSharedCheck_683_;
goto v_resetjp_674_;
}
v_resetjp_674_:
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_681_; 
lean_inc_n(v_a_664_, 2);
lean_inc_ref(v_e_663_);
v___x_677_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0___redArg(v_exprToStructId_668_, v_e_663_, v_a_664_);
v___x_678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_678_, 0, v_e_663_);
lean_ctor_set(v___x_678_, 1, v_a_664_);
v___x_679_ = l_Lean_PersistentArray_push___redArg(v_exprToStructIdEntries_669_, v___x_678_);
if (v_isShared_676_ == 0)
{
lean_ctor_set(v___x_675_, 3, v___x_679_);
lean_ctor_set(v___x_675_, 2, v___x_677_);
v___x_681_ = v___x_675_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v_structs_666_);
lean_ctor_set(v_reuseFailAlloc_682_, 1, v_typeIdOf_667_);
lean_ctor_set(v_reuseFailAlloc_682_, 2, v___x_677_);
lean_ctor_set(v_reuseFailAlloc_682_, 3, v___x_679_);
lean_ctor_set(v_reuseFailAlloc_682_, 4, v_forbiddenNatModules_670_);
lean_ctor_set(v_reuseFailAlloc_682_, 5, v_natStructs_671_);
lean_ctor_set(v_reuseFailAlloc_682_, 6, v_natTypeIdOf_672_);
lean_ctor_set(v_reuseFailAlloc_682_, 7, v_exprToNatStructId_673_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0___boxed(lean_object* v_e_684_, lean_object* v_a_685_, lean_object* v_s_686_){
_start:
{
lean_object* v_res_687_; 
v_res_687_ = l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0(v_e_684_, v_a_685_, v_s_686_);
lean_dec(v_a_685_);
return v_res_687_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1(void){
_start:
{
lean_object* v___x_689_; lean_object* v___x_690_; 
v___x_689_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__0));
v___x_690_ = l_Lean_stringToMessageData(v___x_689_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg(lean_object* v_e_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_){
_start:
{
lean_object* v___f_704_; lean_object* v___x_705_; 
lean_inc(v_a_692_);
lean_inc_ref(v_e_691_);
v___f_704_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_704_, 0, v_e_691_);
lean_closure_set(v___f_704_, 1, v_a_692_);
v___x_705_ = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_e_691_, v_a_693_, v_a_698_);
if (lean_ptr_tag(v___x_705_) == 0)
{
lean_object* v_a_706_; 
v_a_706_ = lean_ctor_get(v___x_705_, 0);
lean_inc(v_a_706_);
lean_dec_ref_known(v___x_705_, 1);
if (lean_obj_tag(v_a_706_) == 1)
{
lean_object* v_val_707_; uint8_t v___x_708_; 
lean_dec_ref(v___f_704_);
v_val_707_ = lean_ctor_get(v_a_706_, 0);
lean_inc(v_val_707_);
lean_dec_ref_known(v_a_706_, 1);
v___x_708_ = lean_nat_dec_eq(v_val_707_, v_a_692_);
lean_dec(v_val_707_);
if (v___x_708_ == 0)
{
lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; 
v___x_709_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1);
v___x_710_ = l_Lean_indentExpr(v_e_691_);
v___x_711_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_711_, 0, v___x_709_);
lean_ctor_set(v___x_711_, 1, v___x_710_);
v___x_712_ = l_Lean_Meta_Sym_getConfig___redArg(v_a_694_);
if (lean_ptr_tag(v___x_712_) == 0)
{
lean_object* v_a_713_; uint8_t v_verbose_714_; 
v_a_713_ = lean_ctor_get(v___x_712_, 0);
lean_inc(v_a_713_);
lean_dec_ref_known(v___x_712_, 1);
v_verbose_714_ = lean_ctor_get_uint8(v_a_713_, 0);
lean_dec(v_a_713_);
if (v_verbose_714_ == 0)
{
lean_dec_ref_known(v___x_711_, 2);
goto v___jp_701_;
}
else
{
lean_object* v___x_715_; 
v___x_715_ = l_Lean_Meta_Sym_reportIssue(v___x_711_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_, v_a_699_);
if (lean_ptr_tag(v___x_715_) == 0)
{
lean_dec_ref_known(v___x_715_, 1);
goto v___jp_701_;
}
else
{
return v___x_715_;
}
}
}
else
{
lean_object* v_a_716_; lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_723_; 
lean_dec_ref_known(v___x_711_, 2);
v_a_716_ = lean_ctor_get(v___x_712_, 0);
v_isSharedCheck_723_ = !lean_is_exclusive(v___x_712_);
if (v_isSharedCheck_723_ == 0)
{
v___x_718_ = v___x_712_;
v_isShared_719_ = v_isSharedCheck_723_;
goto v_resetjp_717_;
}
else
{
lean_inc(v_a_716_);
lean_dec(v___x_712_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_723_;
goto v_resetjp_717_;
}
v_resetjp_717_:
{
lean_object* v___x_721_; 
if (v_isShared_719_ == 0)
{
v___x_721_ = v___x_718_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_722_; 
v_reuseFailAlloc_722_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_722_, 0, v_a_716_);
v___x_721_ = v_reuseFailAlloc_722_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
return v___x_721_;
}
}
}
}
else
{
lean_dec_ref(v_e_691_);
goto v___jp_701_;
}
}
else
{
lean_object* v___x_724_; lean_object* v___x_725_; 
lean_dec(v_a_706_);
lean_dec_ref(v_e_691_);
v___x_724_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_725_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_724_, v___f_704_, v_a_693_);
return v___x_725_;
}
}
else
{
lean_object* v_a_726_; lean_object* v___x_728_; uint8_t v_isShared_729_; uint8_t v_isSharedCheck_733_; 
lean_dec_ref(v___f_704_);
lean_dec_ref(v_e_691_);
v_a_726_ = lean_ctor_get(v___x_705_, 0);
v_isSharedCheck_733_ = !lean_is_exclusive(v___x_705_);
if (v_isSharedCheck_733_ == 0)
{
v___x_728_ = v___x_705_;
v_isShared_729_ = v_isSharedCheck_733_;
goto v_resetjp_727_;
}
else
{
lean_inc(v_a_726_);
lean_dec(v___x_705_);
v___x_728_ = lean_box(0);
v_isShared_729_ = v_isSharedCheck_733_;
goto v_resetjp_727_;
}
v_resetjp_727_:
{
lean_object* v___x_731_; 
if (v_isShared_729_ == 0)
{
v___x_731_ = v___x_728_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v_a_726_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
}
}
}
v___jp_701_:
{
lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_702_ = lean_box(0);
v___x_703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_703_, 0, v___x_702_);
return v___x_703_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___boxed(lean_object* v_e_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_){
_start:
{
lean_object* v_res_744_; 
v_res_744_ = l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg(v_e_734_, v_a_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_, v_a_740_, v_a_741_, v_a_742_);
lean_dec(v_a_742_);
lean_dec_ref(v_a_741_);
lean_dec(v_a_740_);
lean_dec_ref(v_a_739_);
lean_dec(v_a_738_);
lean_dec_ref(v_a_737_);
lean_dec(v_a_736_);
lean_dec(v_a_735_);
return v_res_744_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId(lean_object* v_e_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_){
_start:
{
lean_object* v___x_758_; 
v___x_758_ = l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg(v_e_745_, v_a_746_, v_a_747_, v_a_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_, v_a_756_);
return v___x_758_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___boxed(lean_object* v_e_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_){
_start:
{
lean_object* v_res_772_; 
v_res_772_ = l_Lean_Meta_Grind_Arith_Linear_setTermStructId(v_e_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_);
lean_dec(v_a_770_);
lean_dec_ref(v_a_769_);
lean_dec(v_a_768_);
lean_dec_ref(v_a_767_);
lean_dec(v_a_766_);
lean_dec_ref(v_a_765_);
lean_dec(v_a_764_);
lean_dec_ref(v_a_763_);
lean_dec(v_a_762_);
lean_dec(v_a_761_);
lean_dec(v_a_760_);
return v_res_772_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0(lean_object* v_00_u03b2_773_, lean_object* v_x_774_, lean_object* v_x_775_, lean_object* v_x_776_){
_start:
{
lean_object* v___x_777_; 
v___x_777_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0___redArg(v_x_774_, v_x_775_, v_x_776_);
return v___x_777_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0(lean_object* v_00_u03b2_778_, lean_object* v_x_779_, size_t v_x_780_, size_t v_x_781_, lean_object* v_x_782_, lean_object* v_x_783_){
_start:
{
lean_object* v___x_784_; 
v___x_784_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_x_779_, v_x_780_, v_x_781_, v_x_782_, v_x_783_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___boxed(lean_object* v_00_u03b2_785_, lean_object* v_x_786_, lean_object* v_x_787_, lean_object* v_x_788_, lean_object* v_x_789_, lean_object* v_x_790_){
_start:
{
size_t v_x_6372__boxed_791_; size_t v_x_6373__boxed_792_; lean_object* v_res_793_; 
v_x_6372__boxed_791_ = lean_unbox_usize(v_x_787_);
lean_dec(v_x_787_);
v_x_6373__boxed_792_ = lean_unbox_usize(v_x_788_);
lean_dec(v_x_788_);
v_res_793_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0(v_00_u03b2_785_, v_x_786_, v_x_6372__boxed_791_, v_x_6373__boxed_792_, v_x_789_, v_x_790_);
return v_res_793_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_794_, lean_object* v_n_795_, lean_object* v_k_796_, lean_object* v_v_797_){
_start:
{
lean_object* v___x_798_; 
v___x_798_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1___redArg(v_n_795_, v_k_796_, v_v_797_);
return v___x_798_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_799_, size_t v_depth_800_, lean_object* v_keys_801_, lean_object* v_vals_802_, lean_object* v_heq_803_, lean_object* v_i_804_, lean_object* v_entries_805_){
_start:
{
lean_object* v___x_806_; 
v___x_806_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg(v_depth_800_, v_keys_801_, v_vals_802_, v_i_804_, v_entries_805_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_807_, lean_object* v_depth_808_, lean_object* v_keys_809_, lean_object* v_vals_810_, lean_object* v_heq_811_, lean_object* v_i_812_, lean_object* v_entries_813_){
_start:
{
size_t v_depth_boxed_814_; lean_object* v_res_815_; 
v_depth_boxed_814_ = lean_unbox_usize(v_depth_808_);
lean_dec(v_depth_808_);
v_res_815_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2(v_00_u03b2_807_, v_depth_boxed_814_, v_keys_809_, v_vals_810_, v_heq_811_, v_i_812_, v_entries_813_);
lean_dec_ref(v_vals_810_);
lean_dec_ref(v_keys_809_);
return v_res_815_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_816_, lean_object* v_x_817_, lean_object* v_x_818_, lean_object* v_x_819_, lean_object* v_x_820_){
_start:
{
lean_object* v___x_821_; 
v___x_821_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2___redArg(v_x_817_, v_x_818_, v_x_819_, v_x_820_);
return v___x_821_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0(lean_object* v_msgData_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_){
_start:
{
lean_object* v___x_828_; lean_object* v_env_829_; uint8_t v___x_830_; lean_object* v_env_831_; lean_object* v___x_832_; lean_object* v_toCold_833_; lean_object* v_mctx_834_; lean_object* v_lctx_835_; lean_object* v_options_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; 
v___x_828_ = lean_st_ref_get(v___y_826_);
v_env_829_ = lean_ctor_get(v___x_828_, 0);
lean_inc_ref(v_env_829_);
lean_dec(v___x_828_);
v___x_830_ = 0;
v_env_831_ = l_Lean_Environment_setRecordingDeps(v_env_829_, v___x_830_);
v___x_832_ = lean_st_ref_get(v___y_824_);
v_toCold_833_ = lean_ctor_get(v___y_825_, 0);
v_mctx_834_ = lean_ctor_get(v___x_832_, 0);
lean_inc_ref(v_mctx_834_);
lean_dec(v___x_832_);
v_lctx_835_ = lean_ctor_get(v___y_823_, 2);
v_options_836_ = lean_ctor_get(v_toCold_833_, 2);
lean_inc_ref(v_options_836_);
lean_inc_ref(v_lctx_835_);
v___x_837_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_837_, 0, v_env_831_);
lean_ctor_set(v___x_837_, 1, v_mctx_834_);
lean_ctor_set(v___x_837_, 2, v_lctx_835_);
lean_ctor_set(v___x_837_, 3, v_options_836_);
v___x_838_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_838_, 0, v___x_837_);
lean_ctor_set(v___x_838_, 1, v_msgData_822_);
v___x_839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_839_, 0, v___x_838_);
return v___x_839_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0___boxed(lean_object* v_msgData_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_){
_start:
{
lean_object* v_res_846_; 
v_res_846_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0(v_msgData_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_);
lean_dec(v___y_844_);
lean_dec_ref(v___y_843_);
lean_dec(v___y_842_);
lean_dec_ref(v___y_841_);
return v_res_846_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(lean_object* v_msg_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_){
_start:
{
lean_object* v_ref_853_; lean_object* v___x_854_; lean_object* v_a_855_; lean_object* v___x_857_; uint8_t v_isShared_858_; uint8_t v_isSharedCheck_863_; 
v_ref_853_ = lean_ctor_get(v___y_850_, 2);
v___x_854_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0(v_msg_847_, v___y_848_, v___y_849_, v___y_850_, v___y_851_);
v_a_855_ = lean_ctor_get(v___x_854_, 0);
v_isSharedCheck_863_ = !lean_is_exclusive(v___x_854_);
if (v_isSharedCheck_863_ == 0)
{
v___x_857_ = v___x_854_;
v_isShared_858_ = v_isSharedCheck_863_;
goto v_resetjp_856_;
}
else
{
lean_inc(v_a_855_);
lean_dec(v___x_854_);
v___x_857_ = lean_box(0);
v_isShared_858_ = v_isSharedCheck_863_;
goto v_resetjp_856_;
}
v_resetjp_856_:
{
lean_object* v___x_859_; lean_object* v___x_861_; 
lean_inc(v_ref_853_);
v___x_859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_859_, 0, v_ref_853_);
lean_ctor_set(v___x_859_, 1, v_a_855_);
if (v_isShared_858_ == 0)
{
lean_ctor_set_tag(v___x_857_, 1);
lean_ctor_set(v___x_857_, 0, v___x_859_);
v___x_861_ = v___x_857_;
goto v_reusejp_860_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v___x_859_);
v___x_861_ = v_reuseFailAlloc_862_;
goto v_reusejp_860_;
}
v_reusejp_860_:
{
return v___x_861_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg___boxed(lean_object* v_msg_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_){
_start:
{
lean_object* v_res_870_; 
v_res_870_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v_msg_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_);
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
lean_dec(v___y_866_);
lean_dec_ref(v___y_865_);
return v_res_870_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1(void){
_start:
{
lean_object* v___x_872_; lean_object* v___x_873_; 
v___x_872_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__0));
v___x_873_ = l_Lean_stringToMessageData(v___x_872_);
return v___x_873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst(lean_object* v_a_874_, lean_object* v_a_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_){
_start:
{
lean_object* v___x_886_; 
v___x_886_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_, v_a_881_, v_a_882_, v_a_883_, v_a_884_);
if (lean_ptr_tag(v___x_886_) == 0)
{
lean_object* v_a_887_; lean_object* v___x_889_; uint8_t v_isShared_890_; uint8_t v_isSharedCheck_898_; 
v_a_887_ = lean_ctor_get(v___x_886_, 0);
v_isSharedCheck_898_ = !lean_is_exclusive(v___x_886_);
if (v_isSharedCheck_898_ == 0)
{
v___x_889_ = v___x_886_;
v_isShared_890_ = v_isSharedCheck_898_;
goto v_resetjp_888_;
}
else
{
lean_inc(v_a_887_);
lean_dec(v___x_886_);
v___x_889_ = lean_box(0);
v_isShared_890_ = v_isSharedCheck_898_;
goto v_resetjp_888_;
}
v_resetjp_888_:
{
lean_object* v_noNatDivInst_x3f_891_; 
v_noNatDivInst_x3f_891_ = lean_ctor_get(v_a_887_, 11);
lean_inc(v_noNatDivInst_x3f_891_);
lean_dec(v_a_887_);
if (lean_obj_tag(v_noNatDivInst_x3f_891_) == 1)
{
lean_object* v_val_892_; lean_object* v___x_894_; 
v_val_892_ = lean_ctor_get(v_noNatDivInst_x3f_891_, 0);
lean_inc(v_val_892_);
lean_dec_ref_known(v_noNatDivInst_x3f_891_, 1);
if (v_isShared_890_ == 0)
{
lean_ctor_set(v___x_889_, 0, v_val_892_);
v___x_894_ = v___x_889_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v_val_892_);
v___x_894_ = v_reuseFailAlloc_895_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
return v___x_894_;
}
}
else
{
lean_object* v___x_896_; lean_object* v___x_897_; 
lean_dec(v_noNatDivInst_x3f_891_);
lean_del_object(v___x_889_);
v___x_896_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1);
v___x_897_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_896_, v_a_881_, v_a_882_, v_a_883_, v_a_884_);
return v___x_897_;
}
}
}
else
{
lean_object* v_a_899_; lean_object* v___x_901_; uint8_t v_isShared_902_; uint8_t v_isSharedCheck_906_; 
v_a_899_ = lean_ctor_get(v___x_886_, 0);
v_isSharedCheck_906_ = !lean_is_exclusive(v___x_886_);
if (v_isSharedCheck_906_ == 0)
{
v___x_901_ = v___x_886_;
v_isShared_902_ = v_isSharedCheck_906_;
goto v_resetjp_900_;
}
else
{
lean_inc(v_a_899_);
lean_dec(v___x_886_);
v___x_901_ = lean_box(0);
v_isShared_902_ = v_isSharedCheck_906_;
goto v_resetjp_900_;
}
v_resetjp_900_:
{
lean_object* v___x_904_; 
if (v_isShared_902_ == 0)
{
v___x_904_ = v___x_901_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v_a_899_);
v___x_904_ = v_reuseFailAlloc_905_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
return v___x_904_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___boxed(lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_){
_start:
{
lean_object* v_res_919_; 
v_res_919_ = l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst(v_a_907_, v_a_908_, v_a_909_, v_a_910_, v_a_911_, v_a_912_, v_a_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_);
lean_dec(v_a_917_);
lean_dec_ref(v_a_916_);
lean_dec(v_a_915_);
lean_dec_ref(v_a_914_);
lean_dec(v_a_913_);
lean_dec_ref(v_a_912_);
lean_dec(v_a_911_);
lean_dec_ref(v_a_910_);
lean_dec(v_a_909_);
lean_dec(v_a_908_);
lean_dec(v_a_907_);
return v_res_919_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0(lean_object* v_00_u03b1_920_, lean_object* v_msg_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_){
_start:
{
lean_object* v___x_934_; 
v___x_934_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v_msg_921_, v___y_929_, v___y_930_, v___y_931_, v___y_932_);
return v___x_934_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___boxed(lean_object* v_00_u03b1_935_, lean_object* v_msg_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_){
_start:
{
lean_object* v_res_949_; 
v_res_949_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0(v_00_u03b1_935_, v_msg_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_);
lean_dec(v___y_947_);
lean_dec_ref(v___y_946_);
lean_dec(v___y_945_);
lean_dec_ref(v___y_944_);
lean_dec(v___y_943_);
lean_dec_ref(v___y_942_);
lean_dec(v___y_941_);
lean_dec_ref(v___y_940_);
lean_dec(v___y_939_);
lean_dec(v___y_938_);
lean_dec(v___y_937_);
return v_res_949_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1(void){
_start:
{
lean_object* v___x_951_; lean_object* v___x_952_; 
v___x_951_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__0));
v___x_952_ = l_Lean_stringToMessageData(v___x_951_);
return v___x_952_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLEInst(lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_){
_start:
{
lean_object* v___x_965_; 
v___x_965_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_, v_a_960_, v_a_961_, v_a_962_, v_a_963_);
if (lean_ptr_tag(v___x_965_) == 0)
{
lean_object* v_a_966_; lean_object* v___x_968_; uint8_t v_isShared_969_; uint8_t v_isSharedCheck_977_; 
v_a_966_ = lean_ctor_get(v___x_965_, 0);
v_isSharedCheck_977_ = !lean_is_exclusive(v___x_965_);
if (v_isSharedCheck_977_ == 0)
{
v___x_968_ = v___x_965_;
v_isShared_969_ = v_isSharedCheck_977_;
goto v_resetjp_967_;
}
else
{
lean_inc(v_a_966_);
lean_dec(v___x_965_);
v___x_968_ = lean_box(0);
v_isShared_969_ = v_isSharedCheck_977_;
goto v_resetjp_967_;
}
v_resetjp_967_:
{
lean_object* v_leInst_x3f_970_; 
v_leInst_x3f_970_ = lean_ctor_get(v_a_966_, 5);
lean_inc(v_leInst_x3f_970_);
lean_dec(v_a_966_);
if (lean_obj_tag(v_leInst_x3f_970_) == 1)
{
lean_object* v_val_971_; lean_object* v___x_973_; 
v_val_971_ = lean_ctor_get(v_leInst_x3f_970_, 0);
lean_inc(v_val_971_);
lean_dec_ref_known(v_leInst_x3f_970_, 1);
if (v_isShared_969_ == 0)
{
lean_ctor_set(v___x_968_, 0, v_val_971_);
v___x_973_ = v___x_968_;
goto v_reusejp_972_;
}
else
{
lean_object* v_reuseFailAlloc_974_; 
v_reuseFailAlloc_974_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_974_, 0, v_val_971_);
v___x_973_ = v_reuseFailAlloc_974_;
goto v_reusejp_972_;
}
v_reusejp_972_:
{
return v___x_973_;
}
}
else
{
lean_object* v___x_975_; lean_object* v___x_976_; 
lean_dec(v_leInst_x3f_970_);
lean_del_object(v___x_968_);
v___x_975_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1);
v___x_976_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_975_, v_a_960_, v_a_961_, v_a_962_, v_a_963_);
return v___x_976_;
}
}
}
else
{
lean_object* v_a_978_; lean_object* v___x_980_; uint8_t v_isShared_981_; uint8_t v_isSharedCheck_985_; 
v_a_978_ = lean_ctor_get(v___x_965_, 0);
v_isSharedCheck_985_ = !lean_is_exclusive(v___x_965_);
if (v_isSharedCheck_985_ == 0)
{
v___x_980_ = v___x_965_;
v_isShared_981_ = v_isSharedCheck_985_;
goto v_resetjp_979_;
}
else
{
lean_inc(v_a_978_);
lean_dec(v___x_965_);
v___x_980_ = lean_box(0);
v_isShared_981_ = v_isSharedCheck_985_;
goto v_resetjp_979_;
}
v_resetjp_979_:
{
lean_object* v___x_983_; 
if (v_isShared_981_ == 0)
{
v___x_983_ = v___x_980_;
goto v_reusejp_982_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v_a_978_);
v___x_983_ = v_reuseFailAlloc_984_;
goto v_reusejp_982_;
}
v_reusejp_982_:
{
return v___x_983_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLEInst___boxed(lean_object* v_a_986_, lean_object* v_a_987_, lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_, lean_object* v_a_995_, lean_object* v_a_996_, lean_object* v_a_997_){
_start:
{
lean_object* v_res_998_; 
v_res_998_ = l_Lean_Meta_Grind_Arith_Linear_getLEInst(v_a_986_, v_a_987_, v_a_988_, v_a_989_, v_a_990_, v_a_991_, v_a_992_, v_a_993_, v_a_994_, v_a_995_, v_a_996_);
lean_dec(v_a_996_);
lean_dec_ref(v_a_995_);
lean_dec(v_a_994_);
lean_dec_ref(v_a_993_);
lean_dec(v_a_992_);
lean_dec_ref(v_a_991_);
lean_dec(v_a_990_);
lean_dec_ref(v_a_989_);
lean_dec(v_a_988_);
lean_dec(v_a_987_);
lean_dec(v_a_986_);
return v_res_998_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1(void){
_start:
{
lean_object* v___x_1000_; lean_object* v___x_1001_; 
v___x_1000_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__0));
v___x_1001_ = l_Lean_stringToMessageData(v___x_1000_);
return v___x_1001_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLTInst(lean_object* v_a_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_){
_start:
{
lean_object* v___x_1014_; 
v___x_1014_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_, v_a_1007_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
if (lean_ptr_tag(v___x_1014_) == 0)
{
lean_object* v_a_1015_; lean_object* v___x_1017_; uint8_t v_isShared_1018_; uint8_t v_isSharedCheck_1026_; 
v_a_1015_ = lean_ctor_get(v___x_1014_, 0);
v_isSharedCheck_1026_ = !lean_is_exclusive(v___x_1014_);
if (v_isSharedCheck_1026_ == 0)
{
v___x_1017_ = v___x_1014_;
v_isShared_1018_ = v_isSharedCheck_1026_;
goto v_resetjp_1016_;
}
else
{
lean_inc(v_a_1015_);
lean_dec(v___x_1014_);
v___x_1017_ = lean_box(0);
v_isShared_1018_ = v_isSharedCheck_1026_;
goto v_resetjp_1016_;
}
v_resetjp_1016_:
{
lean_object* v_ltInst_x3f_1019_; 
v_ltInst_x3f_1019_ = lean_ctor_get(v_a_1015_, 6);
lean_inc(v_ltInst_x3f_1019_);
lean_dec(v_a_1015_);
if (lean_obj_tag(v_ltInst_x3f_1019_) == 1)
{
lean_object* v_val_1020_; lean_object* v___x_1022_; 
v_val_1020_ = lean_ctor_get(v_ltInst_x3f_1019_, 0);
lean_inc(v_val_1020_);
lean_dec_ref_known(v_ltInst_x3f_1019_, 1);
if (v_isShared_1018_ == 0)
{
lean_ctor_set(v___x_1017_, 0, v_val_1020_);
v___x_1022_ = v___x_1017_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1023_; 
v_reuseFailAlloc_1023_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1023_, 0, v_val_1020_);
v___x_1022_ = v_reuseFailAlloc_1023_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
return v___x_1022_;
}
}
else
{
lean_object* v___x_1024_; lean_object* v___x_1025_; 
lean_dec(v_ltInst_x3f_1019_);
lean_del_object(v___x_1017_);
v___x_1024_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1);
v___x_1025_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1024_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
return v___x_1025_;
}
}
}
else
{
lean_object* v_a_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1034_; 
v_a_1027_ = lean_ctor_get(v___x_1014_, 0);
v_isSharedCheck_1034_ = !lean_is_exclusive(v___x_1014_);
if (v_isSharedCheck_1034_ == 0)
{
v___x_1029_ = v___x_1014_;
v_isShared_1030_ = v_isSharedCheck_1034_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_a_1027_);
lean_dec(v___x_1014_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1034_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
lean_object* v___x_1032_; 
if (v_isShared_1030_ == 0)
{
v___x_1032_ = v___x_1029_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_a_1027_);
v___x_1032_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
return v___x_1032_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLTInst___boxed(lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_){
_start:
{
lean_object* v_res_1047_; 
v_res_1047_ = l_Lean_Meta_Grind_Arith_Linear_getLTInst(v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_, v_a_1039_, v_a_1040_, v_a_1041_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_);
lean_dec(v_a_1045_);
lean_dec_ref(v_a_1044_);
lean_dec(v_a_1043_);
lean_dec_ref(v_a_1042_);
lean_dec(v_a_1041_);
lean_dec_ref(v_a_1040_);
lean_dec(v_a_1039_);
lean_dec_ref(v_a_1038_);
lean_dec(v_a_1037_);
lean_dec(v_a_1036_);
lean_dec(v_a_1035_);
return v_res_1047_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1(void){
_start:
{
lean_object* v___x_1049_; lean_object* v___x_1050_; 
v___x_1049_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__0));
v___x_1050_ = l_Lean_stringToMessageData(v___x_1049_);
return v___x_1050_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst(lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_){
_start:
{
lean_object* v___x_1063_; 
v___x_1063_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_);
if (lean_ptr_tag(v___x_1063_) == 0)
{
lean_object* v_a_1064_; lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1075_; 
v_a_1064_ = lean_ctor_get(v___x_1063_, 0);
v_isSharedCheck_1075_ = !lean_is_exclusive(v___x_1063_);
if (v_isSharedCheck_1075_ == 0)
{
v___x_1066_ = v___x_1063_;
v_isShared_1067_ = v_isSharedCheck_1075_;
goto v_resetjp_1065_;
}
else
{
lean_inc(v_a_1064_);
lean_dec(v___x_1063_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1075_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
lean_object* v_lawfulOrderLTInst_x3f_1068_; 
v_lawfulOrderLTInst_x3f_1068_ = lean_ctor_get(v_a_1064_, 7);
lean_inc(v_lawfulOrderLTInst_x3f_1068_);
lean_dec(v_a_1064_);
if (lean_obj_tag(v_lawfulOrderLTInst_x3f_1068_) == 1)
{
lean_object* v_val_1069_; lean_object* v___x_1071_; 
v_val_1069_ = lean_ctor_get(v_lawfulOrderLTInst_x3f_1068_, 0);
lean_inc(v_val_1069_);
lean_dec_ref_known(v_lawfulOrderLTInst_x3f_1068_, 1);
if (v_isShared_1067_ == 0)
{
lean_ctor_set(v___x_1066_, 0, v_val_1069_);
v___x_1071_ = v___x_1066_;
goto v_reusejp_1070_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v_val_1069_);
v___x_1071_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1070_;
}
v_reusejp_1070_:
{
return v___x_1071_;
}
}
else
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
lean_dec(v_lawfulOrderLTInst_x3f_1068_);
lean_del_object(v___x_1066_);
v___x_1073_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1);
v___x_1074_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1073_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_);
return v___x_1074_;
}
}
}
else
{
lean_object* v_a_1076_; lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1083_; 
v_a_1076_ = lean_ctor_get(v___x_1063_, 0);
v_isSharedCheck_1083_ = !lean_is_exclusive(v___x_1063_);
if (v_isSharedCheck_1083_ == 0)
{
v___x_1078_ = v___x_1063_;
v_isShared_1079_ = v_isSharedCheck_1083_;
goto v_resetjp_1077_;
}
else
{
lean_inc(v_a_1076_);
lean_dec(v___x_1063_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1083_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
lean_object* v___x_1081_; 
if (v_isShared_1079_ == 0)
{
v___x_1081_ = v___x_1078_;
goto v_reusejp_1080_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v_a_1076_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___boxed(lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_){
_start:
{
lean_object* v_res_1096_; 
v_res_1096_ = l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst(v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_);
lean_dec(v_a_1094_);
lean_dec_ref(v_a_1093_);
lean_dec(v_a_1092_);
lean_dec_ref(v_a_1091_);
lean_dec(v_a_1090_);
lean_dec_ref(v_a_1089_);
lean_dec(v_a_1088_);
lean_dec_ref(v_a_1087_);
lean_dec(v_a_1086_);
lean_dec(v_a_1085_);
lean_dec(v_a_1084_);
return v_res_1096_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1(void){
_start:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; 
v___x_1098_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__0));
v___x_1099_ = l_Lean_stringToMessageData(v___x_1098_);
return v___x_1099_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst(lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_, lean_object* v_a_1108_, lean_object* v_a_1109_, lean_object* v_a_1110_){
_start:
{
lean_object* v___x_1112_; 
v___x_1112_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1100_, v_a_1101_, v_a_1102_, v_a_1103_, v_a_1104_, v_a_1105_, v_a_1106_, v_a_1107_, v_a_1108_, v_a_1109_, v_a_1110_);
if (lean_ptr_tag(v___x_1112_) == 0)
{
lean_object* v_a_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1124_; 
v_a_1113_ = lean_ctor_get(v___x_1112_, 0);
v_isSharedCheck_1124_ = !lean_is_exclusive(v___x_1112_);
if (v_isSharedCheck_1124_ == 0)
{
v___x_1115_ = v___x_1112_;
v_isShared_1116_ = v_isSharedCheck_1124_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_a_1113_);
lean_dec(v___x_1112_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1124_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v_isPreorderInst_x3f_1117_; 
v_isPreorderInst_x3f_1117_ = lean_ctor_get(v_a_1113_, 8);
lean_inc(v_isPreorderInst_x3f_1117_);
lean_dec(v_a_1113_);
if (lean_obj_tag(v_isPreorderInst_x3f_1117_) == 1)
{
lean_object* v_val_1118_; lean_object* v___x_1120_; 
v_val_1118_ = lean_ctor_get(v_isPreorderInst_x3f_1117_, 0);
lean_inc(v_val_1118_);
lean_dec_ref_known(v_isPreorderInst_x3f_1117_, 1);
if (v_isShared_1116_ == 0)
{
lean_ctor_set(v___x_1115_, 0, v_val_1118_);
v___x_1120_ = v___x_1115_;
goto v_reusejp_1119_;
}
else
{
lean_object* v_reuseFailAlloc_1121_; 
v_reuseFailAlloc_1121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1121_, 0, v_val_1118_);
v___x_1120_ = v_reuseFailAlloc_1121_;
goto v_reusejp_1119_;
}
v_reusejp_1119_:
{
return v___x_1120_;
}
}
else
{
lean_object* v___x_1122_; lean_object* v___x_1123_; 
lean_dec(v_isPreorderInst_x3f_1117_);
lean_del_object(v___x_1115_);
v___x_1122_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1);
v___x_1123_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1122_, v_a_1107_, v_a_1108_, v_a_1109_, v_a_1110_);
return v___x_1123_;
}
}
}
else
{
lean_object* v_a_1125_; lean_object* v___x_1127_; uint8_t v_isShared_1128_; uint8_t v_isSharedCheck_1132_; 
v_a_1125_ = lean_ctor_get(v___x_1112_, 0);
v_isSharedCheck_1132_ = !lean_is_exclusive(v___x_1112_);
if (v_isSharedCheck_1132_ == 0)
{
v___x_1127_ = v___x_1112_;
v_isShared_1128_ = v_isSharedCheck_1132_;
goto v_resetjp_1126_;
}
else
{
lean_inc(v_a_1125_);
lean_dec(v___x_1112_);
v___x_1127_ = lean_box(0);
v_isShared_1128_ = v_isSharedCheck_1132_;
goto v_resetjp_1126_;
}
v_resetjp_1126_:
{
lean_object* v___x_1130_; 
if (v_isShared_1128_ == 0)
{
v___x_1130_ = v___x_1127_;
goto v_reusejp_1129_;
}
else
{
lean_object* v_reuseFailAlloc_1131_; 
v_reuseFailAlloc_1131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1131_, 0, v_a_1125_);
v___x_1130_ = v_reuseFailAlloc_1131_;
goto v_reusejp_1129_;
}
v_reusejp_1129_:
{
return v___x_1130_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___boxed(lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_, lean_object* v_a_1144_){
_start:
{
lean_object* v_res_1145_; 
v_res_1145_ = l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst(v_a_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_, v_a_1138_, v_a_1139_, v_a_1140_, v_a_1141_, v_a_1142_, v_a_1143_);
lean_dec(v_a_1143_);
lean_dec_ref(v_a_1142_);
lean_dec(v_a_1141_);
lean_dec_ref(v_a_1140_);
lean_dec(v_a_1139_);
lean_dec_ref(v_a_1138_);
lean_dec(v_a_1137_);
lean_dec_ref(v_a_1136_);
lean_dec(v_a_1135_);
lean_dec(v_a_1134_);
lean_dec(v_a_1133_);
return v_res_1145_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1(void){
_start:
{
lean_object* v___x_1147_; lean_object* v___x_1148_; 
v___x_1147_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__0));
v___x_1148_ = l_Lean_stringToMessageData(v___x_1147_);
return v___x_1148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst(lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_){
_start:
{
lean_object* v___x_1161_; 
v___x_1161_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1149_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_, v_a_1154_, v_a_1155_, v_a_1156_, v_a_1157_, v_a_1158_, v_a_1159_);
if (lean_ptr_tag(v___x_1161_) == 0)
{
lean_object* v_a_1162_; lean_object* v___x_1164_; uint8_t v_isShared_1165_; uint8_t v_isSharedCheck_1173_; 
v_a_1162_ = lean_ctor_get(v___x_1161_, 0);
v_isSharedCheck_1173_ = !lean_is_exclusive(v___x_1161_);
if (v_isSharedCheck_1173_ == 0)
{
v___x_1164_ = v___x_1161_;
v_isShared_1165_ = v_isSharedCheck_1173_;
goto v_resetjp_1163_;
}
else
{
lean_inc(v_a_1162_);
lean_dec(v___x_1161_);
v___x_1164_ = lean_box(0);
v_isShared_1165_ = v_isSharedCheck_1173_;
goto v_resetjp_1163_;
}
v_resetjp_1163_:
{
lean_object* v_orderedAddInst_x3f_1166_; 
v_orderedAddInst_x3f_1166_ = lean_ctor_get(v_a_1162_, 9);
lean_inc(v_orderedAddInst_x3f_1166_);
lean_dec(v_a_1162_);
if (lean_obj_tag(v_orderedAddInst_x3f_1166_) == 1)
{
lean_object* v_val_1167_; lean_object* v___x_1169_; 
v_val_1167_ = lean_ctor_get(v_orderedAddInst_x3f_1166_, 0);
lean_inc(v_val_1167_);
lean_dec_ref_known(v_orderedAddInst_x3f_1166_, 1);
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 0, v_val_1167_);
v___x_1169_ = v___x_1164_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v_val_1167_);
v___x_1169_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
return v___x_1169_;
}
}
else
{
lean_object* v___x_1171_; lean_object* v___x_1172_; 
lean_dec(v_orderedAddInst_x3f_1166_);
lean_del_object(v___x_1164_);
v___x_1171_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1);
v___x_1172_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1171_, v_a_1156_, v_a_1157_, v_a_1158_, v_a_1159_);
return v___x_1172_;
}
}
}
else
{
lean_object* v_a_1174_; lean_object* v___x_1176_; uint8_t v_isShared_1177_; uint8_t v_isSharedCheck_1181_; 
v_a_1174_ = lean_ctor_get(v___x_1161_, 0);
v_isSharedCheck_1181_ = !lean_is_exclusive(v___x_1161_);
if (v_isSharedCheck_1181_ == 0)
{
v___x_1176_ = v___x_1161_;
v_isShared_1177_ = v_isSharedCheck_1181_;
goto v_resetjp_1175_;
}
else
{
lean_inc(v_a_1174_);
lean_dec(v___x_1161_);
v___x_1176_ = lean_box(0);
v_isShared_1177_ = v_isSharedCheck_1181_;
goto v_resetjp_1175_;
}
v_resetjp_1175_:
{
lean_object* v___x_1179_; 
if (v_isShared_1177_ == 0)
{
v___x_1179_ = v___x_1176_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1180_; 
v_reuseFailAlloc_1180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1180_, 0, v_a_1174_);
v___x_1179_ = v_reuseFailAlloc_1180_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
return v___x_1179_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___boxed(lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_){
_start:
{
lean_object* v_res_1194_; 
v_res_1194_ = l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst(v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_);
lean_dec(v_a_1192_);
lean_dec_ref(v_a_1191_);
lean_dec(v_a_1190_);
lean_dec_ref(v_a_1189_);
lean_dec(v_a_1188_);
lean_dec_ref(v_a_1187_);
lean_dec(v_a_1186_);
lean_dec_ref(v_a_1185_);
lean_dec(v_a_1184_);
lean_dec(v_a_1183_);
lean_dec(v_a_1182_);
return v_res_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd(lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_){
_start:
{
lean_object* v___x_1207_; 
v___x_1207_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_, v_a_1199_, v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_);
if (lean_ptr_tag(v___x_1207_) == 0)
{
lean_object* v_a_1208_; lean_object* v___x_1210_; uint8_t v_isShared_1211_; uint8_t v_isSharedCheck_1223_; 
v_a_1208_ = lean_ctor_get(v___x_1207_, 0);
v_isSharedCheck_1223_ = !lean_is_exclusive(v___x_1207_);
if (v_isSharedCheck_1223_ == 0)
{
v___x_1210_ = v___x_1207_;
v_isShared_1211_ = v_isSharedCheck_1223_;
goto v_resetjp_1209_;
}
else
{
lean_inc(v_a_1208_);
lean_dec(v___x_1207_);
v___x_1210_ = lean_box(0);
v_isShared_1211_ = v_isSharedCheck_1223_;
goto v_resetjp_1209_;
}
v_resetjp_1209_:
{
lean_object* v_orderedAddInst_x3f_1212_; 
v_orderedAddInst_x3f_1212_ = lean_ctor_get(v_a_1208_, 9);
lean_inc(v_orderedAddInst_x3f_1212_);
lean_dec(v_a_1208_);
if (!lean_is_scalar(v_orderedAddInst_x3f_1212_))
{
uint8_t v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1221_; 
lean_dec_ref_known(v_orderedAddInst_x3f_1212_, 1);
v___x_1218_ = 1;
v___x_1219_ = lean_box(v___x_1218_);
if (v_isShared_1211_ == 0)
{
lean_ctor_set(v___x_1210_, 0, v___x_1219_);
v___x_1221_ = v___x_1210_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1222_; 
v_reuseFailAlloc_1222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1222_, 0, v___x_1219_);
v___x_1221_ = v_reuseFailAlloc_1222_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
return v___x_1221_;
}
}
else
{
uint8_t v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1216_; 
v___x_1213_ = 0;
v___x_1214_ = lean_box(v___x_1213_);
if (v_isShared_1211_ == 0)
{
lean_ctor_set(v___x_1210_, 0, v___x_1214_);
v___x_1216_ = v___x_1210_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1217_; 
v_reuseFailAlloc_1217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1217_, 0, v___x_1214_);
v___x_1216_ = v_reuseFailAlloc_1217_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
return v___x_1216_;
}
}
}
}
else
{
lean_object* v_a_1224_; lean_object* v___x_1226_; uint8_t v_isShared_1227_; uint8_t v_isSharedCheck_1231_; 
v_a_1224_ = lean_ctor_get(v___x_1207_, 0);
v_isSharedCheck_1231_ = !lean_is_exclusive(v___x_1207_);
if (v_isSharedCheck_1231_ == 0)
{
v___x_1226_ = v___x_1207_;
v_isShared_1227_ = v_isSharedCheck_1231_;
goto v_resetjp_1225_;
}
else
{
lean_inc(v_a_1224_);
lean_dec(v___x_1207_);
v___x_1226_ = lean_box(0);
v_isShared_1227_ = v_isSharedCheck_1231_;
goto v_resetjp_1225_;
}
v_resetjp_1225_:
{
lean_object* v___x_1229_; 
if (v_isShared_1227_ == 0)
{
v___x_1229_ = v___x_1226_;
goto v_reusejp_1228_;
}
else
{
lean_object* v_reuseFailAlloc_1230_; 
v_reuseFailAlloc_1230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1230_, 0, v_a_1224_);
v___x_1229_ = v_reuseFailAlloc_1230_;
goto v_reusejp_1228_;
}
v_reusejp_1228_:
{
return v___x_1229_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd___boxed(lean_object* v_a_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_){
_start:
{
lean_object* v_res_1244_; 
v_res_1244_ = l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd(v_a_1232_, v_a_1233_, v_a_1234_, v_a_1235_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_);
lean_dec(v_a_1242_);
lean_dec_ref(v_a_1241_);
lean_dec(v_a_1240_);
lean_dec_ref(v_a_1239_);
lean_dec(v_a_1238_);
lean_dec_ref(v_a_1237_);
lean_dec(v_a_1236_);
lean_dec_ref(v_a_1235_);
lean_dec(v_a_1234_);
lean_dec(v_a_1233_);
lean_dec(v_a_1232_);
return v_res_1244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg___lam__0(lean_object* v_toPure_1245_, lean_object* v_inst_1246_, lean_object* v_inst_1247_, lean_object* v_____do__lift_1248_){
_start:
{
lean_object* v_ltFn_x3f_1249_; 
v_ltFn_x3f_1249_ = lean_ctor_get(v_____do__lift_1248_, 21);
lean_inc(v_ltFn_x3f_1249_);
lean_dec_ref(v_____do__lift_1248_);
if (lean_obj_tag(v_ltFn_x3f_1249_) == 1)
{
lean_object* v_val_1250_; lean_object* v___x_1251_; 
lean_dec_ref(v_inst_1247_);
lean_dec_ref(v_inst_1246_);
v_val_1250_ = lean_ctor_get(v_ltFn_x3f_1249_, 0);
lean_inc(v_val_1250_);
lean_dec_ref_known(v_ltFn_x3f_1249_, 1);
v___x_1251_ = lean_apply_2(v_toPure_1245_, lean_box(0), v_val_1250_);
return v___x_1251_;
}
else
{
lean_object* v___x_1252_; lean_object* v___x_1253_; 
lean_dec(v_ltFn_x3f_1249_);
lean_dec(v_toPure_1245_);
v___x_1252_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1);
v___x_1253_ = l_Lean_throwError___redArg(v_inst_1246_, v_inst_1247_, v___x_1252_);
return v___x_1253_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg(lean_object* v_inst_1254_, lean_object* v_inst_1255_, lean_object* v_inst_1256_){
_start:
{
lean_object* v_toApplicative_1257_; lean_object* v_toBind_1258_; lean_object* v_toPure_1259_; lean_object* v___f_1260_; lean_object* v___x_1261_; 
v_toApplicative_1257_ = lean_ctor_get(v_inst_1254_, 0);
v_toBind_1258_ = lean_ctor_get(v_inst_1254_, 1);
lean_inc(v_toBind_1258_);
v_toPure_1259_ = lean_ctor_get(v_toApplicative_1257_, 1);
lean_inc(v_toPure_1259_);
v___f_1260_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1260_, 0, v_toPure_1259_);
lean_closure_set(v___f_1260_, 1, v_inst_1254_);
lean_closure_set(v___f_1260_, 2, v_inst_1255_);
v___x_1261_ = lean_apply_4(v_toBind_1258_, lean_box(0), lean_box(0), v_inst_1256_, v___f_1260_);
return v___x_1261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn(lean_object* v_m_1262_, lean_object* v_inst_1263_, lean_object* v_inst_1264_, lean_object* v_inst_1265_){
_start:
{
lean_object* v___x_1266_; 
v___x_1266_ = l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg(v_inst_1263_, v_inst_1264_, v_inst_1265_);
return v___x_1266_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1268_; lean_object* v___x_1269_; 
v___x_1268_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__0));
v___x_1269_ = l_Lean_stringToMessageData(v___x_1268_);
return v___x_1269_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0(lean_object* v_toPure_1270_, lean_object* v_inst_1271_, lean_object* v_inst_1272_, lean_object* v_____do__lift_1273_){
_start:
{
lean_object* v_leFn_x3f_1274_; 
v_leFn_x3f_1274_ = lean_ctor_get(v_____do__lift_1273_, 20);
lean_inc(v_leFn_x3f_1274_);
lean_dec_ref(v_____do__lift_1273_);
if (lean_obj_tag(v_leFn_x3f_1274_) == 1)
{
lean_object* v_val_1275_; lean_object* v___x_1276_; 
lean_dec_ref(v_inst_1272_);
lean_dec_ref(v_inst_1271_);
v_val_1275_ = lean_ctor_get(v_leFn_x3f_1274_, 0);
lean_inc(v_val_1275_);
lean_dec_ref_known(v_leFn_x3f_1274_, 1);
v___x_1276_ = lean_apply_2(v_toPure_1270_, lean_box(0), v_val_1275_);
return v___x_1276_;
}
else
{
lean_object* v___x_1277_; lean_object* v___x_1278_; 
lean_dec(v_leFn_x3f_1274_);
lean_dec(v_toPure_1270_);
v___x_1277_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1);
v___x_1278_ = l_Lean_throwError___redArg(v_inst_1271_, v_inst_1272_, v___x_1277_);
return v___x_1278_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg(lean_object* v_inst_1279_, lean_object* v_inst_1280_, lean_object* v_inst_1281_){
_start:
{
lean_object* v_toApplicative_1282_; lean_object* v_toBind_1283_; lean_object* v_toPure_1284_; lean_object* v___f_1285_; lean_object* v___x_1286_; 
v_toApplicative_1282_ = lean_ctor_get(v_inst_1279_, 0);
v_toBind_1283_ = lean_ctor_get(v_inst_1279_, 1);
lean_inc(v_toBind_1283_);
v_toPure_1284_ = lean_ctor_get(v_toApplicative_1282_, 1);
lean_inc(v_toPure_1284_);
v___f_1285_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1285_, 0, v_toPure_1284_);
lean_closure_set(v___f_1285_, 1, v_inst_1279_);
lean_closure_set(v___f_1285_, 2, v_inst_1280_);
v___x_1286_ = lean_apply_4(v_toBind_1283_, lean_box(0), lean_box(0), v_inst_1281_, v___f_1285_);
return v___x_1286_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn(lean_object* v_m_1287_, lean_object* v_inst_1288_, lean_object* v_inst_1289_, lean_object* v_inst_1290_){
_start:
{
lean_object* v___x_1291_; 
v___x_1291_ = l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg(v_inst_1288_, v_inst_1289_, v_inst_1290_);
return v___x_1291_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1(void){
_start:
{
lean_object* v___x_1293_; lean_object* v___x_1294_; 
v___x_1293_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__0));
v___x_1294_ = l_Lean_stringToMessageData(v___x_1293_);
return v___x_1294_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst(lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_){
_start:
{
lean_object* v___x_1307_; 
v___x_1307_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_);
if (lean_ptr_tag(v___x_1307_) == 0)
{
lean_object* v_a_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1319_; 
v_a_1308_ = lean_ctor_get(v___x_1307_, 0);
v_isSharedCheck_1319_ = !lean_is_exclusive(v___x_1307_);
if (v_isSharedCheck_1319_ == 0)
{
v___x_1310_ = v___x_1307_;
v_isShared_1311_ = v_isSharedCheck_1319_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_a_1308_);
lean_dec(v___x_1307_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1319_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v_isLinearInst_x3f_1312_; 
v_isLinearInst_x3f_1312_ = lean_ctor_get(v_a_1308_, 10);
lean_inc(v_isLinearInst_x3f_1312_);
lean_dec(v_a_1308_);
if (lean_obj_tag(v_isLinearInst_x3f_1312_) == 1)
{
lean_object* v_val_1313_; lean_object* v___x_1315_; 
v_val_1313_ = lean_ctor_get(v_isLinearInst_x3f_1312_, 0);
lean_inc(v_val_1313_);
lean_dec_ref_known(v_isLinearInst_x3f_1312_, 1);
if (v_isShared_1311_ == 0)
{
lean_ctor_set(v___x_1310_, 0, v_val_1313_);
v___x_1315_ = v___x_1310_;
goto v_reusejp_1314_;
}
else
{
lean_object* v_reuseFailAlloc_1316_; 
v_reuseFailAlloc_1316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1316_, 0, v_val_1313_);
v___x_1315_ = v_reuseFailAlloc_1316_;
goto v_reusejp_1314_;
}
v_reusejp_1314_:
{
return v___x_1315_;
}
}
else
{
lean_object* v___x_1317_; lean_object* v___x_1318_; 
lean_dec(v_isLinearInst_x3f_1312_);
lean_del_object(v___x_1310_);
v___x_1317_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1);
v___x_1318_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1317_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_);
return v___x_1318_;
}
}
}
else
{
lean_object* v_a_1320_; lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1327_; 
v_a_1320_ = lean_ctor_get(v___x_1307_, 0);
v_isSharedCheck_1327_ = !lean_is_exclusive(v___x_1307_);
if (v_isSharedCheck_1327_ == 0)
{
v___x_1322_ = v___x_1307_;
v_isShared_1323_ = v_isSharedCheck_1327_;
goto v_resetjp_1321_;
}
else
{
lean_inc(v_a_1320_);
lean_dec(v___x_1307_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1327_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1325_; 
if (v_isShared_1323_ == 0)
{
v___x_1325_ = v___x_1322_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v_a_1320_);
v___x_1325_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
return v___x_1325_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___boxed(lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_){
_start:
{
lean_object* v_res_1340_; 
v_res_1340_ = l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst(v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_);
lean_dec(v_a_1338_);
lean_dec_ref(v_a_1337_);
lean_dec(v_a_1336_);
lean_dec_ref(v_a_1335_);
lean_dec(v_a_1334_);
lean_dec_ref(v_a_1333_);
lean_dec(v_a_1332_);
lean_dec_ref(v_a_1331_);
lean_dec(v_a_1330_);
lean_dec(v_a_1329_);
lean_dec(v_a_1328_);
return v_res_1340_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1(void){
_start:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1342_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__0));
v___x_1343_ = l_Lean_stringToMessageData(v___x_1342_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getRingInst(lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_, lean_object* v_a_1349_, lean_object* v_a_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_){
_start:
{
lean_object* v___x_1356_; 
v___x_1356_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_, v_a_1349_, v_a_1350_, v_a_1351_, v_a_1352_, v_a_1353_, v_a_1354_);
if (lean_ptr_tag(v___x_1356_) == 0)
{
lean_object* v_a_1357_; lean_object* v___x_1359_; uint8_t v_isShared_1360_; uint8_t v_isSharedCheck_1368_; 
v_a_1357_ = lean_ctor_get(v___x_1356_, 0);
v_isSharedCheck_1368_ = !lean_is_exclusive(v___x_1356_);
if (v_isSharedCheck_1368_ == 0)
{
v___x_1359_ = v___x_1356_;
v_isShared_1360_ = v_isSharedCheck_1368_;
goto v_resetjp_1358_;
}
else
{
lean_inc(v_a_1357_);
lean_dec(v___x_1356_);
v___x_1359_ = lean_box(0);
v_isShared_1360_ = v_isSharedCheck_1368_;
goto v_resetjp_1358_;
}
v_resetjp_1358_:
{
lean_object* v_ringInst_x3f_1361_; 
v_ringInst_x3f_1361_ = lean_ctor_get(v_a_1357_, 12);
lean_inc(v_ringInst_x3f_1361_);
lean_dec(v_a_1357_);
if (lean_obj_tag(v_ringInst_x3f_1361_) == 1)
{
lean_object* v_val_1362_; lean_object* v___x_1364_; 
v_val_1362_ = lean_ctor_get(v_ringInst_x3f_1361_, 0);
lean_inc(v_val_1362_);
lean_dec_ref_known(v_ringInst_x3f_1361_, 1);
if (v_isShared_1360_ == 0)
{
lean_ctor_set(v___x_1359_, 0, v_val_1362_);
v___x_1364_ = v___x_1359_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v_val_1362_);
v___x_1364_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
return v___x_1364_;
}
}
else
{
lean_object* v___x_1366_; lean_object* v___x_1367_; 
lean_dec(v_ringInst_x3f_1361_);
lean_del_object(v___x_1359_);
v___x_1366_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1);
v___x_1367_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1366_, v_a_1351_, v_a_1352_, v_a_1353_, v_a_1354_);
return v___x_1367_;
}
}
}
else
{
lean_object* v_a_1369_; lean_object* v___x_1371_; uint8_t v_isShared_1372_; uint8_t v_isSharedCheck_1376_; 
v_a_1369_ = lean_ctor_get(v___x_1356_, 0);
v_isSharedCheck_1376_ = !lean_is_exclusive(v___x_1356_);
if (v_isSharedCheck_1376_ == 0)
{
v___x_1371_ = v___x_1356_;
v_isShared_1372_ = v_isSharedCheck_1376_;
goto v_resetjp_1370_;
}
else
{
lean_inc(v_a_1369_);
lean_dec(v___x_1356_);
v___x_1371_ = lean_box(0);
v_isShared_1372_ = v_isSharedCheck_1376_;
goto v_resetjp_1370_;
}
v_resetjp_1370_:
{
lean_object* v___x_1374_; 
if (v_isShared_1372_ == 0)
{
v___x_1374_ = v___x_1371_;
goto v_reusejp_1373_;
}
else
{
lean_object* v_reuseFailAlloc_1375_; 
v_reuseFailAlloc_1375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1375_, 0, v_a_1369_);
v___x_1374_ = v_reuseFailAlloc_1375_;
goto v_reusejp_1373_;
}
v_reusejp_1373_:
{
return v___x_1374_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getRingInst___boxed(lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_, lean_object* v_a_1388_){
_start:
{
lean_object* v_res_1389_; 
v_res_1389_ = l_Lean_Meta_Grind_Arith_Linear_getRingInst(v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_, v_a_1387_);
lean_dec(v_a_1387_);
lean_dec_ref(v_a_1386_);
lean_dec(v_a_1385_);
lean_dec_ref(v_a_1384_);
lean_dec(v_a_1383_);
lean_dec_ref(v_a_1382_);
lean_dec(v_a_1381_);
lean_dec_ref(v_a_1380_);
lean_dec(v_a_1379_);
lean_dec(v_a_1378_);
lean_dec(v_a_1377_);
return v_res_1389_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1(void){
_start:
{
lean_object* v___x_1391_; lean_object* v___x_1392_; 
v___x_1391_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__0));
v___x_1392_ = l_Lean_stringToMessageData(v___x_1391_);
return v___x_1392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getCommRingInst(lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_, lean_object* v_a_1400_, lean_object* v_a_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_){
_start:
{
lean_object* v___x_1405_; 
v___x_1405_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_, v_a_1397_, v_a_1398_, v_a_1399_, v_a_1400_, v_a_1401_, v_a_1402_, v_a_1403_);
if (lean_ptr_tag(v___x_1405_) == 0)
{
lean_object* v_a_1406_; lean_object* v___x_1408_; uint8_t v_isShared_1409_; uint8_t v_isSharedCheck_1417_; 
v_a_1406_ = lean_ctor_get(v___x_1405_, 0);
v_isSharedCheck_1417_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1417_ == 0)
{
v___x_1408_ = v___x_1405_;
v_isShared_1409_ = v_isSharedCheck_1417_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_a_1406_);
lean_dec(v___x_1405_);
v___x_1408_ = lean_box(0);
v_isShared_1409_ = v_isSharedCheck_1417_;
goto v_resetjp_1407_;
}
v_resetjp_1407_:
{
lean_object* v_commRingInst_x3f_1410_; 
v_commRingInst_x3f_1410_ = lean_ctor_get(v_a_1406_, 13);
lean_inc(v_commRingInst_x3f_1410_);
lean_dec(v_a_1406_);
if (lean_obj_tag(v_commRingInst_x3f_1410_) == 1)
{
lean_object* v_val_1411_; lean_object* v___x_1413_; 
v_val_1411_ = lean_ctor_get(v_commRingInst_x3f_1410_, 0);
lean_inc(v_val_1411_);
lean_dec_ref_known(v_commRingInst_x3f_1410_, 1);
if (v_isShared_1409_ == 0)
{
lean_ctor_set(v___x_1408_, 0, v_val_1411_);
v___x_1413_ = v___x_1408_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v_val_1411_);
v___x_1413_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
return v___x_1413_;
}
}
else
{
lean_object* v___x_1415_; lean_object* v___x_1416_; 
lean_dec(v_commRingInst_x3f_1410_);
lean_del_object(v___x_1408_);
v___x_1415_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1);
v___x_1416_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1415_, v_a_1400_, v_a_1401_, v_a_1402_, v_a_1403_);
return v___x_1416_;
}
}
}
else
{
lean_object* v_a_1418_; lean_object* v___x_1420_; uint8_t v_isShared_1421_; uint8_t v_isSharedCheck_1425_; 
v_a_1418_ = lean_ctor_get(v___x_1405_, 0);
v_isSharedCheck_1425_ = !lean_is_exclusive(v___x_1405_);
if (v_isSharedCheck_1425_ == 0)
{
v___x_1420_ = v___x_1405_;
v_isShared_1421_ = v_isSharedCheck_1425_;
goto v_resetjp_1419_;
}
else
{
lean_inc(v_a_1418_);
lean_dec(v___x_1405_);
v___x_1420_ = lean_box(0);
v_isShared_1421_ = v_isSharedCheck_1425_;
goto v_resetjp_1419_;
}
v_resetjp_1419_:
{
lean_object* v___x_1423_; 
if (v_isShared_1421_ == 0)
{
v___x_1423_ = v___x_1420_;
goto v_reusejp_1422_;
}
else
{
lean_object* v_reuseFailAlloc_1424_; 
v_reuseFailAlloc_1424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1424_, 0, v_a_1418_);
v___x_1423_ = v_reuseFailAlloc_1424_;
goto v_reusejp_1422_;
}
v_reusejp_1422_:
{
return v___x_1423_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___boxed(lean_object* v_a_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_){
_start:
{
lean_object* v_res_1438_; 
v_res_1438_ = l_Lean_Meta_Grind_Arith_Linear_getCommRingInst(v_a_1426_, v_a_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_);
lean_dec(v_a_1436_);
lean_dec_ref(v_a_1435_);
lean_dec(v_a_1434_);
lean_dec_ref(v_a_1433_);
lean_dec(v_a_1432_);
lean_dec_ref(v_a_1431_);
lean_dec(v_a_1430_);
lean_dec_ref(v_a_1429_);
lean_dec(v_a_1428_);
lean_dec(v_a_1427_);
lean_dec(v_a_1426_);
return v_res_1438_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1(void){
_start:
{
lean_object* v___x_1440_; lean_object* v___x_1441_; 
v___x_1440_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__0));
v___x_1441_ = l_Lean_stringToMessageData(v___x_1440_);
return v___x_1441_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst(lean_object* v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_){
_start:
{
lean_object* v___x_1454_; 
v___x_1454_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1442_, v_a_1443_, v_a_1444_, v_a_1445_, v_a_1446_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_, v_a_1451_, v_a_1452_);
if (lean_ptr_tag(v___x_1454_) == 0)
{
lean_object* v_a_1455_; lean_object* v___x_1457_; uint8_t v_isShared_1458_; uint8_t v_isSharedCheck_1466_; 
v_a_1455_ = lean_ctor_get(v___x_1454_, 0);
v_isSharedCheck_1466_ = !lean_is_exclusive(v___x_1454_);
if (v_isSharedCheck_1466_ == 0)
{
v___x_1457_ = v___x_1454_;
v_isShared_1458_ = v_isSharedCheck_1466_;
goto v_resetjp_1456_;
}
else
{
lean_inc(v_a_1455_);
lean_dec(v___x_1454_);
v___x_1457_ = lean_box(0);
v_isShared_1458_ = v_isSharedCheck_1466_;
goto v_resetjp_1456_;
}
v_resetjp_1456_:
{
lean_object* v_orderedRingInst_x3f_1459_; 
v_orderedRingInst_x3f_1459_ = lean_ctor_get(v_a_1455_, 14);
lean_inc(v_orderedRingInst_x3f_1459_);
lean_dec(v_a_1455_);
if (lean_obj_tag(v_orderedRingInst_x3f_1459_) == 1)
{
lean_object* v_val_1460_; lean_object* v___x_1462_; 
v_val_1460_ = lean_ctor_get(v_orderedRingInst_x3f_1459_, 0);
lean_inc(v_val_1460_);
lean_dec_ref_known(v_orderedRingInst_x3f_1459_, 1);
if (v_isShared_1458_ == 0)
{
lean_ctor_set(v___x_1457_, 0, v_val_1460_);
v___x_1462_ = v___x_1457_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1463_; 
v_reuseFailAlloc_1463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1463_, 0, v_val_1460_);
v___x_1462_ = v_reuseFailAlloc_1463_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
return v___x_1462_;
}
}
else
{
lean_object* v___x_1464_; lean_object* v___x_1465_; 
lean_dec(v_orderedRingInst_x3f_1459_);
lean_del_object(v___x_1457_);
v___x_1464_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1);
v___x_1465_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1464_, v_a_1449_, v_a_1450_, v_a_1451_, v_a_1452_);
return v___x_1465_;
}
}
}
else
{
lean_object* v_a_1467_; lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1474_; 
v_a_1467_ = lean_ctor_get(v___x_1454_, 0);
v_isSharedCheck_1474_ = !lean_is_exclusive(v___x_1454_);
if (v_isSharedCheck_1474_ == 0)
{
v___x_1469_ = v___x_1454_;
v_isShared_1470_ = v_isSharedCheck_1474_;
goto v_resetjp_1468_;
}
else
{
lean_inc(v_a_1467_);
lean_dec(v___x_1454_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1474_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
lean_object* v___x_1472_; 
if (v_isShared_1470_ == 0)
{
v___x_1472_ = v___x_1469_;
goto v_reusejp_1471_;
}
else
{
lean_object* v_reuseFailAlloc_1473_; 
v_reuseFailAlloc_1473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1473_, 0, v_a_1467_);
v___x_1472_ = v_reuseFailAlloc_1473_;
goto v_reusejp_1471_;
}
v_reusejp_1471_:
{
return v___x_1472_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___boxed(lean_object* v_a_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_){
_start:
{
lean_object* v_res_1487_; 
v_res_1487_ = l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst(v_a_1475_, v_a_1476_, v_a_1477_, v_a_1478_, v_a_1479_, v_a_1480_, v_a_1481_, v_a_1482_, v_a_1483_, v_a_1484_, v_a_1485_);
lean_dec(v_a_1485_);
lean_dec_ref(v_a_1484_);
lean_dec(v_a_1483_);
lean_dec_ref(v_a_1482_);
lean_dec(v_a_1481_);
lean_dec_ref(v_a_1480_);
lean_dec(v_a_1479_);
lean_dec_ref(v_a_1478_);
lean_dec(v_a_1477_);
lean_dec(v_a_1476_);
lean_dec(v_a_1475_);
return v_res_1487_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go_spec__0(lean_object* v_a_1488_){
_start:
{
lean_object* v___x_1489_; 
v___x_1489_ = l_Rat_ofInt(v_a_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go(lean_object* v_a_1490_, lean_object* v_v_1491_, lean_object* v_a_1492_){
_start:
{
if (!lean_is_scalar(v_a_1492_))
{
lean_object* v_k_1494_; lean_object* v_v_1495_; lean_object* v_p_1496_; lean_object* v_size_1497_; uint8_t v___x_1498_; 
v_k_1494_ = lean_ctor_get(v_a_1492_, 0);
lean_inc(v_k_1494_);
v_v_1495_ = lean_ctor_get(v_a_1492_, 1);
lean_inc(v_v_1495_);
v_p_1496_ = lean_ctor_get(v_a_1492_, 2);
lean_inc(v_p_1496_);
lean_dec_ref_known(v_a_1492_, 3);
v_size_1497_ = lean_ctor_get(v_a_1490_, 2);
v___x_1498_ = lean_nat_dec_lt(v_v_1495_, v_size_1497_);
if (v___x_1498_ == 0)
{
lean_object* v___x_1499_; 
lean_dec(v_p_1496_);
lean_dec(v_v_1495_);
lean_dec(v_k_1494_);
lean_dec_ref(v_v_1491_);
v___x_1499_ = lean_box(0);
return v___x_1499_;
}
else
{
lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; 
v___x_1500_ = l_instInhabitedRat;
v___x_1501_ = l_Rat_ofInt(v_k_1494_);
v___x_1502_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1500_, v_a_1490_, v_v_1495_);
lean_dec(v_v_1495_);
v___x_1503_ = l_Rat_mul(v___x_1501_, v___x_1502_);
lean_dec_ref(v___x_1501_);
v___x_1504_ = l_Rat_add(v_v_1491_, v___x_1503_);
v_v_1491_ = v___x_1504_;
v_a_1492_ = v_p_1496_;
goto _start;
}
}
else
{
lean_object* v___x_1493_; 
v___x_1493_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1493_, 0, v_v_1491_);
return v___x_1493_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go___boxed(lean_object* v_a_1506_, lean_object* v_v_1507_, lean_object* v_a_1508_){
_start:
{
lean_object* v_res_1509_; 
v_res_1509_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go(v_a_1506_, v_v_1507_, v_a_1508_);
lean_dec_ref(v_a_1506_);
return v_res_1509_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_Linarith_Poly_eval_x3f_spec__0(lean_object* v_a_1510_){
_start:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; 
v___x_1511_ = lean_nat_to_int(v_a_1510_);
v___x_1512_ = l_Rat_ofInt(v___x_1511_);
return v___x_1512_;
}
}
static lean_object* _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0(void){
_start:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; 
v___x_1513_ = lean_unsigned_to_nat(0u);
v___x_1514_ = l_Nat_cast___at___00Lean_Grind_Linarith_Poly_eval_x3f_spec__0(v___x_1513_);
return v___x_1514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_eval_x3f(lean_object* v_p_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_){
_start:
{
lean_object* v___x_1528_; 
v___x_1528_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1516_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_, v_a_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_);
if (lean_ptr_tag(v___x_1528_) == 0)
{
lean_object* v_a_1529_; lean_object* v___x_1531_; uint8_t v_isShared_1532_; uint8_t v_isSharedCheck_1539_; 
v_a_1529_ = lean_ctor_get(v___x_1528_, 0);
v_isSharedCheck_1539_ = !lean_is_exclusive(v___x_1528_);
if (v_isSharedCheck_1539_ == 0)
{
v___x_1531_ = v___x_1528_;
v_isShared_1532_ = v_isSharedCheck_1539_;
goto v_resetjp_1530_;
}
else
{
lean_inc(v_a_1529_);
lean_dec(v___x_1528_);
v___x_1531_ = lean_box(0);
v_isShared_1532_ = v_isSharedCheck_1539_;
goto v_resetjp_1530_;
}
v_resetjp_1530_:
{
lean_object* v_assignment_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1537_; 
v_assignment_1533_ = lean_ctor_get(v_a_1529_, 35);
lean_inc_ref(v_assignment_1533_);
lean_dec(v_a_1529_);
v___x_1534_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0, &l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0_once, _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0);
v___x_1535_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go(v_assignment_1533_, v___x_1534_, v_p_1515_);
lean_dec_ref(v_assignment_1533_);
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 0, v___x_1535_);
v___x_1537_ = v___x_1531_;
goto v_reusejp_1536_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v___x_1535_);
v___x_1537_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1536_;
}
v_reusejp_1536_:
{
return v___x_1537_;
}
}
}
else
{
lean_object* v_a_1540_; lean_object* v___x_1542_; uint8_t v_isShared_1543_; uint8_t v_isSharedCheck_1547_; 
lean_dec(v_p_1515_);
v_a_1540_ = lean_ctor_get(v___x_1528_, 0);
v_isSharedCheck_1547_ = !lean_is_exclusive(v___x_1528_);
if (v_isSharedCheck_1547_ == 0)
{
v___x_1542_ = v___x_1528_;
v_isShared_1543_ = v_isSharedCheck_1547_;
goto v_resetjp_1541_;
}
else
{
lean_inc(v_a_1540_);
lean_dec(v___x_1528_);
v___x_1542_ = lean_box(0);
v_isShared_1543_ = v_isSharedCheck_1547_;
goto v_resetjp_1541_;
}
v_resetjp_1541_:
{
lean_object* v___x_1545_; 
if (v_isShared_1543_ == 0)
{
v___x_1545_ = v___x_1542_;
goto v_reusejp_1544_;
}
else
{
lean_object* v_reuseFailAlloc_1546_; 
v_reuseFailAlloc_1546_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1546_, 0, v_a_1540_);
v___x_1545_ = v_reuseFailAlloc_1546_;
goto v_reusejp_1544_;
}
v_reusejp_1544_:
{
return v___x_1545_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_eval_x3f___boxed(lean_object* v_p_1548_, lean_object* v_a_1549_, lean_object* v_a_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_, lean_object* v_a_1558_, lean_object* v_a_1559_, lean_object* v_a_1560_){
_start:
{
lean_object* v_res_1561_; 
v_res_1561_ = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1548_, v_a_1549_, v_a_1550_, v_a_1551_, v_a_1552_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_, v_a_1559_);
lean_dec(v_a_1559_);
lean_dec_ref(v_a_1558_);
lean_dec(v_a_1557_);
lean_dec_ref(v_a_1556_);
lean_dec(v_a_1555_);
lean_dec_ref(v_a_1554_);
lean_dec(v_a_1553_);
lean_dec_ref(v_a_1552_);
lean_dec(v_a_1551_);
lean_dec(v_a_1550_);
lean_dec(v_a_1549_);
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Nat_cast___at___00Lean_Grind_Linarith_Poly_eval_x3f_spec__0_spec__0(lean_object* v_a_1562_){
_start:
{
lean_object* v___x_1563_; 
v___x_1563_ = lean_nat_to_int(v_a_1562_);
return v___x_1563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied(lean_object* v_c_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_, lean_object* v_a_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_){
_start:
{
lean_object* v_p_1577_; uint8_t v_strict_1578_; lean_object* v___x_1579_; 
v_p_1577_ = lean_ctor_get(v_c_1564_, 0);
lean_inc(v_p_1577_);
v_strict_1578_ = lean_ctor_get_uint8(v_c_1564_, sizeof(void*)*2);
lean_dec_ref(v_c_1564_);
v___x_1579_ = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1577_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_, v_a_1569_, v_a_1570_, v_a_1571_, v_a_1572_, v_a_1573_, v_a_1574_, v_a_1575_);
if (lean_ptr_tag(v___x_1579_) == 0)
{
lean_object* v_a_1580_; lean_object* v___x_1582_; uint8_t v_isShared_1583_; uint8_t v_isSharedCheck_1605_; 
v_a_1580_ = lean_ctor_get(v___x_1579_, 0);
v_isSharedCheck_1605_ = !lean_is_exclusive(v___x_1579_);
if (v_isSharedCheck_1605_ == 0)
{
v___x_1582_ = v___x_1579_;
v_isShared_1583_ = v_isSharedCheck_1605_;
goto v_resetjp_1581_;
}
else
{
lean_inc(v_a_1580_);
lean_dec(v___x_1579_);
v___x_1582_ = lean_box(0);
v_isShared_1583_ = v_isSharedCheck_1605_;
goto v_resetjp_1581_;
}
v_resetjp_1581_:
{
if (lean_obj_tag(v_a_1580_) == 1)
{
if (v_strict_1578_ == 0)
{
lean_object* v_val_1584_; lean_object* v___x_1585_; uint8_t v___x_1586_; uint8_t v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1590_; 
v_val_1584_ = lean_ctor_get(v_a_1580_, 0);
lean_inc(v_val_1584_);
lean_dec_ref_known(v_a_1580_, 1);
v___x_1585_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0, &l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0_once, _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0);
v___x_1586_ = l_Rat_instDecidableLe(v_val_1584_, v___x_1585_);
v___x_1587_ = l_Lean_Bool_toLBool(v___x_1586_);
v___x_1588_ = lean_box(v___x_1587_);
if (v_isShared_1583_ == 0)
{
lean_ctor_set(v___x_1582_, 0, v___x_1588_);
v___x_1590_ = v___x_1582_;
goto v_reusejp_1589_;
}
else
{
lean_object* v_reuseFailAlloc_1591_; 
v_reuseFailAlloc_1591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1591_, 0, v___x_1588_);
v___x_1590_ = v_reuseFailAlloc_1591_;
goto v_reusejp_1589_;
}
v_reusejp_1589_:
{
return v___x_1590_;
}
}
else
{
lean_object* v_val_1592_; lean_object* v___x_1593_; uint8_t v___x_1594_; uint8_t v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1598_; 
v_val_1592_ = lean_ctor_get(v_a_1580_, 0);
lean_inc(v_val_1592_);
lean_dec_ref_known(v_a_1580_, 1);
v___x_1593_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0, &l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0_once, _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0);
v___x_1594_ = l_Rat_blt(v_val_1592_, v___x_1593_);
v___x_1595_ = l_Lean_Bool_toLBool(v___x_1594_);
v___x_1596_ = lean_box(v___x_1595_);
if (v_isShared_1583_ == 0)
{
lean_ctor_set(v___x_1582_, 0, v___x_1596_);
v___x_1598_ = v___x_1582_;
goto v_reusejp_1597_;
}
else
{
lean_object* v_reuseFailAlloc_1599_; 
v_reuseFailAlloc_1599_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1599_, 0, v___x_1596_);
v___x_1598_ = v_reuseFailAlloc_1599_;
goto v_reusejp_1597_;
}
v_reusejp_1597_:
{
return v___x_1598_;
}
}
}
else
{
uint8_t v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1603_; 
lean_dec(v_a_1580_);
v___x_1600_ = 2;
v___x_1601_ = lean_box(v___x_1600_);
if (v_isShared_1583_ == 0)
{
lean_ctor_set(v___x_1582_, 0, v___x_1601_);
v___x_1603_ = v___x_1582_;
goto v_reusejp_1602_;
}
else
{
lean_object* v_reuseFailAlloc_1604_; 
v_reuseFailAlloc_1604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1604_, 0, v___x_1601_);
v___x_1603_ = v_reuseFailAlloc_1604_;
goto v_reusejp_1602_;
}
v_reusejp_1602_:
{
return v___x_1603_;
}
}
}
}
else
{
lean_object* v_a_1606_; lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1613_; 
v_a_1606_ = lean_ctor_get(v___x_1579_, 0);
v_isSharedCheck_1613_ = !lean_is_exclusive(v___x_1579_);
if (v_isSharedCheck_1613_ == 0)
{
v___x_1608_ = v___x_1579_;
v_isShared_1609_ = v_isSharedCheck_1613_;
goto v_resetjp_1607_;
}
else
{
lean_inc(v_a_1606_);
lean_dec(v___x_1579_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1613_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
lean_object* v___x_1611_; 
if (v_isShared_1609_ == 0)
{
v___x_1611_ = v___x_1608_;
goto v_reusejp_1610_;
}
else
{
lean_object* v_reuseFailAlloc_1612_; 
v_reuseFailAlloc_1612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1612_, 0, v_a_1606_);
v___x_1611_ = v_reuseFailAlloc_1612_;
goto v_reusejp_1610_;
}
v_reusejp_1610_:
{
return v___x_1611_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied___boxed(lean_object* v_c_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_){
_start:
{
lean_object* v_res_1627_; 
v_res_1627_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied(v_c_1614_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_);
lean_dec(v_a_1625_);
lean_dec_ref(v_a_1624_);
lean_dec(v_a_1623_);
lean_dec_ref(v_a_1622_);
lean_dec(v_a_1621_);
lean_dec_ref(v_a_1620_);
lean_dec(v_a_1619_);
lean_dec_ref(v_a_1618_);
lean_dec(v_a_1617_);
lean_dec(v_a_1616_);
lean_dec(v_a_1615_);
return v_res_1627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied(lean_object* v_c_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_, lean_object* v_a_1639_){
_start:
{
lean_object* v_p_1641_; lean_object* v___x_1642_; 
v_p_1641_ = lean_ctor_get(v_c_1628_, 0);
lean_inc(v_p_1641_);
lean_dec_ref(v_c_1628_);
v___x_1642_ = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1641_, v_a_1629_, v_a_1630_, v_a_1631_, v_a_1632_, v_a_1633_, v_a_1634_, v_a_1635_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_);
if (lean_ptr_tag(v___x_1642_) == 0)
{
lean_object* v_a_1643_; lean_object* v___x_1645_; uint8_t v_isShared_1646_; uint8_t v_isSharedCheck_1662_; 
v_a_1643_ = lean_ctor_get(v___x_1642_, 0);
v_isSharedCheck_1662_ = !lean_is_exclusive(v___x_1642_);
if (v_isSharedCheck_1662_ == 0)
{
v___x_1645_ = v___x_1642_;
v_isShared_1646_ = v_isSharedCheck_1662_;
goto v_resetjp_1644_;
}
else
{
lean_inc(v_a_1643_);
lean_dec(v___x_1642_);
v___x_1645_ = lean_box(0);
v_isShared_1646_ = v_isSharedCheck_1662_;
goto v_resetjp_1644_;
}
v_resetjp_1644_:
{
uint8_t v___y_1648_; 
if (lean_obj_tag(v_a_1643_) == 1)
{
lean_object* v_val_1654_; lean_object* v___x_1655_; uint8_t v___x_1656_; 
v_val_1654_ = lean_ctor_get(v_a_1643_, 0);
lean_inc(v_val_1654_);
lean_dec_ref_known(v_a_1643_, 1);
v___x_1655_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0, &l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0_once, _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0);
v___x_1656_ = l_instDecidableEqRat_decEq(v_val_1654_, v___x_1655_);
lean_dec(v_val_1654_);
if (v___x_1656_ == 0)
{
uint8_t v___x_1657_; 
v___x_1657_ = 1;
v___y_1648_ = v___x_1657_;
goto v___jp_1647_;
}
else
{
uint8_t v___x_1658_; 
v___x_1658_ = 0;
v___y_1648_ = v___x_1658_;
goto v___jp_1647_;
}
}
else
{
uint8_t v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; 
lean_del_object(v___x_1645_);
lean_dec(v_a_1643_);
v___x_1659_ = 2;
v___x_1660_ = lean_box(v___x_1659_);
v___x_1661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1661_, 0, v___x_1660_);
return v___x_1661_;
}
v___jp_1647_:
{
uint8_t v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1652_; 
v___x_1649_ = l_Lean_Bool_toLBool(v___y_1648_);
v___x_1650_ = lean_box(v___x_1649_);
if (v_isShared_1646_ == 0)
{
lean_ctor_set(v___x_1645_, 0, v___x_1650_);
v___x_1652_ = v___x_1645_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v___x_1650_);
v___x_1652_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
return v___x_1652_;
}
}
}
}
else
{
lean_object* v_a_1663_; lean_object* v___x_1665_; uint8_t v_isShared_1666_; uint8_t v_isSharedCheck_1670_; 
v_a_1663_ = lean_ctor_get(v___x_1642_, 0);
v_isSharedCheck_1670_ = !lean_is_exclusive(v___x_1642_);
if (v_isSharedCheck_1670_ == 0)
{
v___x_1665_ = v___x_1642_;
v_isShared_1666_ = v_isSharedCheck_1670_;
goto v_resetjp_1664_;
}
else
{
lean_inc(v_a_1663_);
lean_dec(v___x_1642_);
v___x_1665_ = lean_box(0);
v_isShared_1666_ = v_isSharedCheck_1670_;
goto v_resetjp_1664_;
}
v_resetjp_1664_:
{
lean_object* v___x_1668_; 
if (v_isShared_1666_ == 0)
{
v___x_1668_ = v___x_1665_;
goto v_reusejp_1667_;
}
else
{
lean_object* v_reuseFailAlloc_1669_; 
v_reuseFailAlloc_1669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1669_, 0, v_a_1663_);
v___x_1668_ = v_reuseFailAlloc_1669_;
goto v_reusejp_1667_;
}
v_reusejp_1667_:
{
return v___x_1668_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied___boxed(lean_object* v_c_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_, lean_object* v_a_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_){
_start:
{
lean_object* v_res_1684_; 
v_res_1684_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied(v_c_1671_, v_a_1672_, v_a_1673_, v_a_1674_, v_a_1675_, v_a_1676_, v_a_1677_, v_a_1678_, v_a_1679_, v_a_1680_, v_a_1681_, v_a_1682_);
lean_dec(v_a_1682_);
lean_dec_ref(v_a_1681_);
lean_dec(v_a_1680_);
lean_dec_ref(v_a_1679_);
lean_dec(v_a_1678_);
lean_dec_ref(v_a_1677_);
lean_dec(v_a_1676_);
lean_dec_ref(v_a_1675_);
lean_dec(v_a_1674_);
lean_dec(v_a_1673_);
lean_dec(v_a_1672_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0(lean_object* v_a_1685_, lean_object* v_x_1686_, lean_object* v_s_1687_){
_start:
{
lean_object* v_structs_1688_; lean_object* v_typeIdOf_1689_; lean_object* v_exprToStructId_1690_; lean_object* v_exprToStructIdEntries_1691_; lean_object* v_forbiddenNatModules_1692_; lean_object* v_natStructs_1693_; lean_object* v_natTypeIdOf_1694_; lean_object* v_exprToNatStructId_1695_; lean_object* v___x_1696_; uint8_t v___x_1697_; 
v_structs_1688_ = lean_ctor_get(v_s_1687_, 0);
v_typeIdOf_1689_ = lean_ctor_get(v_s_1687_, 1);
v_exprToStructId_1690_ = lean_ctor_get(v_s_1687_, 2);
v_exprToStructIdEntries_1691_ = lean_ctor_get(v_s_1687_, 3);
v_forbiddenNatModules_1692_ = lean_ctor_get(v_s_1687_, 4);
v_natStructs_1693_ = lean_ctor_get(v_s_1687_, 5);
v_natTypeIdOf_1694_ = lean_ctor_get(v_s_1687_, 6);
v_exprToNatStructId_1695_ = lean_ctor_get(v_s_1687_, 7);
v___x_1696_ = lean_array_get_size(v_structs_1688_);
v___x_1697_ = lean_nat_dec_lt(v_a_1685_, v___x_1696_);
if (v___x_1697_ == 0)
{
return v_s_1687_;
}
else
{
lean_object* v___x_1699_; uint8_t v_isShared_1700_; uint8_t v_isSharedCheck_1759_; 
lean_inc_ref(v_exprToNatStructId_1695_);
lean_inc_ref(v_natTypeIdOf_1694_);
lean_inc_ref(v_natStructs_1693_);
lean_inc_ref(v_forbiddenNatModules_1692_);
lean_inc_ref(v_exprToStructIdEntries_1691_);
lean_inc_ref(v_exprToStructId_1690_);
lean_inc_ref(v_typeIdOf_1689_);
lean_inc_ref(v_structs_1688_);
v_isSharedCheck_1759_ = !lean_is_exclusive(v_s_1687_);
if (v_isSharedCheck_1759_ == 0)
{
lean_object* v_unused_1760_; lean_object* v_unused_1761_; lean_object* v_unused_1762_; lean_object* v_unused_1763_; lean_object* v_unused_1764_; lean_object* v_unused_1765_; lean_object* v_unused_1766_; lean_object* v_unused_1767_; 
v_unused_1760_ = lean_ctor_get(v_s_1687_, 7);
lean_dec(v_unused_1760_);
v_unused_1761_ = lean_ctor_get(v_s_1687_, 6);
lean_dec(v_unused_1761_);
v_unused_1762_ = lean_ctor_get(v_s_1687_, 5);
lean_dec(v_unused_1762_);
v_unused_1763_ = lean_ctor_get(v_s_1687_, 4);
lean_dec(v_unused_1763_);
v_unused_1764_ = lean_ctor_get(v_s_1687_, 3);
lean_dec(v_unused_1764_);
v_unused_1765_ = lean_ctor_get(v_s_1687_, 2);
lean_dec(v_unused_1765_);
v_unused_1766_ = lean_ctor_get(v_s_1687_, 1);
lean_dec(v_unused_1766_);
v_unused_1767_ = lean_ctor_get(v_s_1687_, 0);
lean_dec(v_unused_1767_);
v___x_1699_ = v_s_1687_;
v_isShared_1700_ = v_isSharedCheck_1759_;
goto v_resetjp_1698_;
}
else
{
lean_dec(v_s_1687_);
v___x_1699_ = lean_box(0);
v_isShared_1700_ = v_isSharedCheck_1759_;
goto v_resetjp_1698_;
}
v_resetjp_1698_:
{
lean_object* v_v_1701_; lean_object* v_id_1702_; lean_object* v_ringId_x3f_1703_; lean_object* v_type_1704_; lean_object* v_u_1705_; lean_object* v_intModuleInst_1706_; lean_object* v_leInst_x3f_1707_; lean_object* v_ltInst_x3f_1708_; lean_object* v_lawfulOrderLTInst_x3f_1709_; lean_object* v_isPreorderInst_x3f_1710_; lean_object* v_orderedAddInst_x3f_1711_; lean_object* v_isLinearInst_x3f_1712_; lean_object* v_noNatDivInst_x3f_1713_; lean_object* v_ringInst_x3f_1714_; lean_object* v_commRingInst_x3f_1715_; lean_object* v_orderedRingInst_x3f_1716_; lean_object* v_fieldInst_x3f_1717_; lean_object* v_charInst_x3f_1718_; lean_object* v_zero_1719_; lean_object* v_ofNatZero_1720_; lean_object* v_one_x3f_1721_; lean_object* v_leFn_x3f_1722_; lean_object* v_ltFn_x3f_1723_; lean_object* v_addFn_1724_; lean_object* v_zsmulFn_1725_; lean_object* v_nsmulFn_1726_; lean_object* v_zsmulFn_x3f_1727_; lean_object* v_nsmulFn_x3f_1728_; lean_object* v_homomulFn_x3f_1729_; lean_object* v_subFn_1730_; lean_object* v_negFn_1731_; lean_object* v_vars_1732_; lean_object* v_varMap_1733_; lean_object* v_lowers_1734_; lean_object* v_uppers_1735_; lean_object* v_diseqs_1736_; lean_object* v_assignment_1737_; uint8_t v_caseSplits_1738_; lean_object* v_conflict_x3f_1739_; lean_object* v_diseqSplits_1740_; lean_object* v_elimEqs_1741_; lean_object* v_elimStack_1742_; lean_object* v_occurs_1743_; lean_object* v_ignored_1744_; lean_object* v___x_1746_; uint8_t v_isShared_1747_; uint8_t v_isSharedCheck_1758_; 
v_v_1701_ = lean_array_fget(v_structs_1688_, v_a_1685_);
v_id_1702_ = lean_ctor_get(v_v_1701_, 0);
v_ringId_x3f_1703_ = lean_ctor_get(v_v_1701_, 1);
v_type_1704_ = lean_ctor_get(v_v_1701_, 2);
v_u_1705_ = lean_ctor_get(v_v_1701_, 3);
v_intModuleInst_1706_ = lean_ctor_get(v_v_1701_, 4);
v_leInst_x3f_1707_ = lean_ctor_get(v_v_1701_, 5);
v_ltInst_x3f_1708_ = lean_ctor_get(v_v_1701_, 6);
v_lawfulOrderLTInst_x3f_1709_ = lean_ctor_get(v_v_1701_, 7);
v_isPreorderInst_x3f_1710_ = lean_ctor_get(v_v_1701_, 8);
v_orderedAddInst_x3f_1711_ = lean_ctor_get(v_v_1701_, 9);
v_isLinearInst_x3f_1712_ = lean_ctor_get(v_v_1701_, 10);
v_noNatDivInst_x3f_1713_ = lean_ctor_get(v_v_1701_, 11);
v_ringInst_x3f_1714_ = lean_ctor_get(v_v_1701_, 12);
v_commRingInst_x3f_1715_ = lean_ctor_get(v_v_1701_, 13);
v_orderedRingInst_x3f_1716_ = lean_ctor_get(v_v_1701_, 14);
v_fieldInst_x3f_1717_ = lean_ctor_get(v_v_1701_, 15);
v_charInst_x3f_1718_ = lean_ctor_get(v_v_1701_, 16);
v_zero_1719_ = lean_ctor_get(v_v_1701_, 17);
v_ofNatZero_1720_ = lean_ctor_get(v_v_1701_, 18);
v_one_x3f_1721_ = lean_ctor_get(v_v_1701_, 19);
v_leFn_x3f_1722_ = lean_ctor_get(v_v_1701_, 20);
v_ltFn_x3f_1723_ = lean_ctor_get(v_v_1701_, 21);
v_addFn_1724_ = lean_ctor_get(v_v_1701_, 22);
v_zsmulFn_1725_ = lean_ctor_get(v_v_1701_, 23);
v_nsmulFn_1726_ = lean_ctor_get(v_v_1701_, 24);
v_zsmulFn_x3f_1727_ = lean_ctor_get(v_v_1701_, 25);
v_nsmulFn_x3f_1728_ = lean_ctor_get(v_v_1701_, 26);
v_homomulFn_x3f_1729_ = lean_ctor_get(v_v_1701_, 27);
v_subFn_1730_ = lean_ctor_get(v_v_1701_, 28);
v_negFn_1731_ = lean_ctor_get(v_v_1701_, 29);
v_vars_1732_ = lean_ctor_get(v_v_1701_, 30);
v_varMap_1733_ = lean_ctor_get(v_v_1701_, 31);
v_lowers_1734_ = lean_ctor_get(v_v_1701_, 32);
v_uppers_1735_ = lean_ctor_get(v_v_1701_, 33);
v_diseqs_1736_ = lean_ctor_get(v_v_1701_, 34);
v_assignment_1737_ = lean_ctor_get(v_v_1701_, 35);
v_caseSplits_1738_ = lean_ctor_get_uint8(v_v_1701_, sizeof(void*)*42);
v_conflict_x3f_1739_ = lean_ctor_get(v_v_1701_, 36);
v_diseqSplits_1740_ = lean_ctor_get(v_v_1701_, 37);
v_elimEqs_1741_ = lean_ctor_get(v_v_1701_, 38);
v_elimStack_1742_ = lean_ctor_get(v_v_1701_, 39);
v_occurs_1743_ = lean_ctor_get(v_v_1701_, 40);
v_ignored_1744_ = lean_ctor_get(v_v_1701_, 41);
v_isSharedCheck_1758_ = !lean_is_exclusive(v_v_1701_);
if (v_isSharedCheck_1758_ == 0)
{
v___x_1746_ = v_v_1701_;
v_isShared_1747_ = v_isSharedCheck_1758_;
goto v_resetjp_1745_;
}
else
{
lean_inc(v_ignored_1744_);
lean_inc(v_occurs_1743_);
lean_inc(v_elimStack_1742_);
lean_inc(v_elimEqs_1741_);
lean_inc(v_diseqSplits_1740_);
lean_inc(v_conflict_x3f_1739_);
lean_inc(v_assignment_1737_);
lean_inc(v_diseqs_1736_);
lean_inc(v_uppers_1735_);
lean_inc(v_lowers_1734_);
lean_inc(v_varMap_1733_);
lean_inc(v_vars_1732_);
lean_inc(v_negFn_1731_);
lean_inc(v_subFn_1730_);
lean_inc(v_homomulFn_x3f_1729_);
lean_inc(v_nsmulFn_x3f_1728_);
lean_inc(v_zsmulFn_x3f_1727_);
lean_inc(v_nsmulFn_1726_);
lean_inc(v_zsmulFn_1725_);
lean_inc(v_addFn_1724_);
lean_inc(v_ltFn_x3f_1723_);
lean_inc(v_leFn_x3f_1722_);
lean_inc(v_one_x3f_1721_);
lean_inc(v_ofNatZero_1720_);
lean_inc(v_zero_1719_);
lean_inc(v_charInst_x3f_1718_);
lean_inc(v_fieldInst_x3f_1717_);
lean_inc(v_orderedRingInst_x3f_1716_);
lean_inc(v_commRingInst_x3f_1715_);
lean_inc(v_ringInst_x3f_1714_);
lean_inc(v_noNatDivInst_x3f_1713_);
lean_inc(v_isLinearInst_x3f_1712_);
lean_inc(v_orderedAddInst_x3f_1711_);
lean_inc(v_isPreorderInst_x3f_1710_);
lean_inc(v_lawfulOrderLTInst_x3f_1709_);
lean_inc(v_ltInst_x3f_1708_);
lean_inc(v_leInst_x3f_1707_);
lean_inc(v_intModuleInst_1706_);
lean_inc(v_u_1705_);
lean_inc(v_type_1704_);
lean_inc(v_ringId_x3f_1703_);
lean_inc(v_id_1702_);
lean_dec(v_v_1701_);
v___x_1746_ = lean_box(0);
v_isShared_1747_ = v_isSharedCheck_1758_;
goto v_resetjp_1745_;
}
v_resetjp_1745_:
{
lean_object* v___x_1748_; lean_object* v_xs_x27_1749_; lean_object* v___x_1750_; lean_object* v___x_1752_; 
v___x_1748_ = lean_box(0);
v_xs_x27_1749_ = lean_array_fset(v_structs_1688_, v_a_1685_, v___x_1748_);
v___x_1750_ = l_Lean_Meta_Grind_Arith_shrink(v_assignment_1737_, v_x_1686_);
if (v_isShared_1747_ == 0)
{
lean_ctor_set(v___x_1746_, 35, v___x_1750_);
v___x_1752_ = v___x_1746_;
goto v_reusejp_1751_;
}
else
{
lean_object* v_reuseFailAlloc_1757_; 
v_reuseFailAlloc_1757_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_1757_, 0, v_id_1702_);
lean_ctor_set(v_reuseFailAlloc_1757_, 1, v_ringId_x3f_1703_);
lean_ctor_set(v_reuseFailAlloc_1757_, 2, v_type_1704_);
lean_ctor_set(v_reuseFailAlloc_1757_, 3, v_u_1705_);
lean_ctor_set(v_reuseFailAlloc_1757_, 4, v_intModuleInst_1706_);
lean_ctor_set(v_reuseFailAlloc_1757_, 5, v_leInst_x3f_1707_);
lean_ctor_set(v_reuseFailAlloc_1757_, 6, v_ltInst_x3f_1708_);
lean_ctor_set(v_reuseFailAlloc_1757_, 7, v_lawfulOrderLTInst_x3f_1709_);
lean_ctor_set(v_reuseFailAlloc_1757_, 8, v_isPreorderInst_x3f_1710_);
lean_ctor_set(v_reuseFailAlloc_1757_, 9, v_orderedAddInst_x3f_1711_);
lean_ctor_set(v_reuseFailAlloc_1757_, 10, v_isLinearInst_x3f_1712_);
lean_ctor_set(v_reuseFailAlloc_1757_, 11, v_noNatDivInst_x3f_1713_);
lean_ctor_set(v_reuseFailAlloc_1757_, 12, v_ringInst_x3f_1714_);
lean_ctor_set(v_reuseFailAlloc_1757_, 13, v_commRingInst_x3f_1715_);
lean_ctor_set(v_reuseFailAlloc_1757_, 14, v_orderedRingInst_x3f_1716_);
lean_ctor_set(v_reuseFailAlloc_1757_, 15, v_fieldInst_x3f_1717_);
lean_ctor_set(v_reuseFailAlloc_1757_, 16, v_charInst_x3f_1718_);
lean_ctor_set(v_reuseFailAlloc_1757_, 17, v_zero_1719_);
lean_ctor_set(v_reuseFailAlloc_1757_, 18, v_ofNatZero_1720_);
lean_ctor_set(v_reuseFailAlloc_1757_, 19, v_one_x3f_1721_);
lean_ctor_set(v_reuseFailAlloc_1757_, 20, v_leFn_x3f_1722_);
lean_ctor_set(v_reuseFailAlloc_1757_, 21, v_ltFn_x3f_1723_);
lean_ctor_set(v_reuseFailAlloc_1757_, 22, v_addFn_1724_);
lean_ctor_set(v_reuseFailAlloc_1757_, 23, v_zsmulFn_1725_);
lean_ctor_set(v_reuseFailAlloc_1757_, 24, v_nsmulFn_1726_);
lean_ctor_set(v_reuseFailAlloc_1757_, 25, v_zsmulFn_x3f_1727_);
lean_ctor_set(v_reuseFailAlloc_1757_, 26, v_nsmulFn_x3f_1728_);
lean_ctor_set(v_reuseFailAlloc_1757_, 27, v_homomulFn_x3f_1729_);
lean_ctor_set(v_reuseFailAlloc_1757_, 28, v_subFn_1730_);
lean_ctor_set(v_reuseFailAlloc_1757_, 29, v_negFn_1731_);
lean_ctor_set(v_reuseFailAlloc_1757_, 30, v_vars_1732_);
lean_ctor_set(v_reuseFailAlloc_1757_, 31, v_varMap_1733_);
lean_ctor_set(v_reuseFailAlloc_1757_, 32, v_lowers_1734_);
lean_ctor_set(v_reuseFailAlloc_1757_, 33, v_uppers_1735_);
lean_ctor_set(v_reuseFailAlloc_1757_, 34, v_diseqs_1736_);
lean_ctor_set(v_reuseFailAlloc_1757_, 35, v___x_1750_);
lean_ctor_set(v_reuseFailAlloc_1757_, 36, v_conflict_x3f_1739_);
lean_ctor_set(v_reuseFailAlloc_1757_, 37, v_diseqSplits_1740_);
lean_ctor_set(v_reuseFailAlloc_1757_, 38, v_elimEqs_1741_);
lean_ctor_set(v_reuseFailAlloc_1757_, 39, v_elimStack_1742_);
lean_ctor_set(v_reuseFailAlloc_1757_, 40, v_occurs_1743_);
lean_ctor_set(v_reuseFailAlloc_1757_, 41, v_ignored_1744_);
lean_ctor_set_uint8(v_reuseFailAlloc_1757_, sizeof(void*)*42, v_caseSplits_1738_);
v___x_1752_ = v_reuseFailAlloc_1757_;
goto v_reusejp_1751_;
}
v_reusejp_1751_:
{
lean_object* v___x_1753_; lean_object* v___x_1755_; 
v___x_1753_ = lean_array_fset(v_xs_x27_1749_, v_a_1685_, v___x_1752_);
if (v_isShared_1700_ == 0)
{
lean_ctor_set(v___x_1699_, 0, v___x_1753_);
v___x_1755_ = v___x_1699_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1753_);
lean_ctor_set(v_reuseFailAlloc_1756_, 1, v_typeIdOf_1689_);
lean_ctor_set(v_reuseFailAlloc_1756_, 2, v_exprToStructId_1690_);
lean_ctor_set(v_reuseFailAlloc_1756_, 3, v_exprToStructIdEntries_1691_);
lean_ctor_set(v_reuseFailAlloc_1756_, 4, v_forbiddenNatModules_1692_);
lean_ctor_set(v_reuseFailAlloc_1756_, 5, v_natStructs_1693_);
lean_ctor_set(v_reuseFailAlloc_1756_, 6, v_natTypeIdOf_1694_);
lean_ctor_set(v_reuseFailAlloc_1756_, 7, v_exprToNatStructId_1695_);
v___x_1755_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
return v___x_1755_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0___boxed(lean_object* v_a_1768_, lean_object* v_x_1769_, lean_object* v_s_1770_){
_start:
{
lean_object* v_res_1771_; 
v_res_1771_ = l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0(v_a_1768_, v_x_1769_, v_s_1770_);
lean_dec(v_x_1769_);
lean_dec(v_a_1768_);
return v_res_1771_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(lean_object* v_x_1772_, lean_object* v_a_1773_, lean_object* v_a_1774_){
_start:
{
lean_object* v___f_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; 
lean_inc(v_a_1773_);
v___f_1776_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1776_, 0, v_a_1773_);
lean_closure_set(v___f_1776_, 1, v_x_1772_);
v___x_1777_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_1778_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1777_, v___f_1776_, v_a_1774_);
return v___x_1778_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___boxed(lean_object* v_x_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_){
_start:
{
lean_object* v_res_1783_; 
v_res_1783_ = l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(v_x_1779_, v_a_1780_, v_a_1781_);
lean_dec(v_a_1781_);
lean_dec(v_a_1780_);
return v_res_1783_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom(lean_object* v_x_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_){
_start:
{
lean_object* v___x_1797_; 
v___x_1797_ = l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(v_x_1784_, v_a_1785_, v_a_1786_);
return v___x_1797_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___boxed(lean_object* v_x_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_){
_start:
{
lean_object* v_res_1811_; 
v_res_1811_ = l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom(v_x_1798_, v_a_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_);
lean_dec(v_a_1809_);
lean_dec_ref(v_a_1808_);
lean_dec(v_a_1807_);
lean_dec_ref(v_a_1806_);
lean_dec(v_a_1805_);
lean_dec_ref(v_a_1804_);
lean_dec(v_a_1803_);
lean_dec_ref(v_a_1802_);
lean_dec(v_a_1801_);
lean_dec(v_a_1800_);
lean_dec(v_a_1799_);
return v_res_1811_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getVar(lean_object* v_x_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_){
_start:
{
lean_object* v___x_1825_; lean_object* v___x_1826_; 
v___x_1825_ = l_Lean_instInhabitedExpr;
v___x_1826_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_, v_a_1821_, v_a_1822_, v_a_1823_);
if (lean_ptr_tag(v___x_1826_) == 0)
{
lean_object* v_a_1827_; lean_object* v___x_1829_; uint8_t v_isShared_1830_; uint8_t v_isSharedCheck_1842_; 
v_a_1827_ = lean_ctor_get(v___x_1826_, 0);
v_isSharedCheck_1842_ = !lean_is_exclusive(v___x_1826_);
if (v_isSharedCheck_1842_ == 0)
{
v___x_1829_ = v___x_1826_;
v_isShared_1830_ = v_isSharedCheck_1842_;
goto v_resetjp_1828_;
}
else
{
lean_inc(v_a_1827_);
lean_dec(v___x_1826_);
v___x_1829_ = lean_box(0);
v_isShared_1830_ = v_isSharedCheck_1842_;
goto v_resetjp_1828_;
}
v_resetjp_1828_:
{
lean_object* v_vars_1831_; lean_object* v_size_1832_; uint8_t v___x_1833_; 
v_vars_1831_ = lean_ctor_get(v_a_1827_, 30);
lean_inc_ref(v_vars_1831_);
lean_dec(v_a_1827_);
v_size_1832_ = lean_ctor_get(v_vars_1831_, 2);
v___x_1833_ = lean_nat_dec_lt(v_x_1812_, v_size_1832_);
if (v___x_1833_ == 0)
{
lean_object* v___x_1834_; lean_object* v___x_1836_; 
lean_dec_ref(v_vars_1831_);
v___x_1834_ = l_outOfBounds___redArg(v___x_1825_);
if (v_isShared_1830_ == 0)
{
lean_ctor_set(v___x_1829_, 0, v___x_1834_);
v___x_1836_ = v___x_1829_;
goto v_reusejp_1835_;
}
else
{
lean_object* v_reuseFailAlloc_1837_; 
v_reuseFailAlloc_1837_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1837_, 0, v___x_1834_);
v___x_1836_ = v_reuseFailAlloc_1837_;
goto v_reusejp_1835_;
}
v_reusejp_1835_:
{
return v___x_1836_;
}
}
else
{
lean_object* v___x_1838_; lean_object* v___x_1840_; 
v___x_1838_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1825_, v_vars_1831_, v_x_1812_);
lean_dec_ref(v_vars_1831_);
if (v_isShared_1830_ == 0)
{
lean_ctor_set(v___x_1829_, 0, v___x_1838_);
v___x_1840_ = v___x_1829_;
goto v_reusejp_1839_;
}
else
{
lean_object* v_reuseFailAlloc_1841_; 
v_reuseFailAlloc_1841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1841_, 0, v___x_1838_);
v___x_1840_ = v_reuseFailAlloc_1841_;
goto v_reusejp_1839_;
}
v_reusejp_1839_:
{
return v___x_1840_;
}
}
}
}
else
{
lean_object* v_a_1843_; lean_object* v___x_1845_; uint8_t v_isShared_1846_; uint8_t v_isSharedCheck_1850_; 
v_a_1843_ = lean_ctor_get(v___x_1826_, 0);
v_isSharedCheck_1850_ = !lean_is_exclusive(v___x_1826_);
if (v_isSharedCheck_1850_ == 0)
{
v___x_1845_ = v___x_1826_;
v_isShared_1846_ = v_isSharedCheck_1850_;
goto v_resetjp_1844_;
}
else
{
lean_inc(v_a_1843_);
lean_dec(v___x_1826_);
v___x_1845_ = lean_box(0);
v_isShared_1846_ = v_isSharedCheck_1850_;
goto v_resetjp_1844_;
}
v_resetjp_1844_:
{
lean_object* v___x_1848_; 
if (v_isShared_1846_ == 0)
{
v___x_1848_ = v___x_1845_;
goto v_reusejp_1847_;
}
else
{
lean_object* v_reuseFailAlloc_1849_; 
v_reuseFailAlloc_1849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1849_, 0, v_a_1843_);
v___x_1848_ = v_reuseFailAlloc_1849_;
goto v_reusejp_1847_;
}
v_reusejp_1847_:
{
return v___x_1848_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getVar___boxed(lean_object* v_x_1851_, lean_object* v_a_1852_, lean_object* v_a_1853_, lean_object* v_a_1854_, lean_object* v_a_1855_, lean_object* v_a_1856_, lean_object* v_a_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_){
_start:
{
lean_object* v_res_1864_; 
v_res_1864_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_x_1851_, v_a_1852_, v_a_1853_, v_a_1854_, v_a_1855_, v_a_1856_, v_a_1857_, v_a_1858_, v_a_1859_, v_a_1860_, v_a_1861_, v_a_1862_);
lean_dec(v_a_1862_);
lean_dec_ref(v_a_1861_);
lean_dec(v_a_1860_);
lean_dec_ref(v_a_1859_);
lean_dec(v_a_1858_);
lean_dec_ref(v_a_1857_);
lean_dec(v_a_1856_);
lean_dec_ref(v_a_1855_);
lean_dec(v_a_1854_);
lean_dec(v_a_1853_);
lean_dec(v_a_1852_);
lean_dec(v_x_1851_);
return v_res_1864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_inconsistent(lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_){
_start:
{
lean_object* v___x_1877_; 
v___x_1877_ = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_1866_);
if (lean_ptr_tag(v___x_1877_) == 0)
{
lean_object* v_a_1878_; uint8_t v___x_1879_; 
v_a_1878_ = lean_ctor_get(v___x_1877_, 0);
v___x_1879_ = lean_unbox(v_a_1878_);
if (v___x_1879_ == 0)
{
lean_object* v___x_1880_; 
lean_inc(v_a_1878_);
lean_dec_ref_known(v___x_1877_, 1);
v___x_1880_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1865_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_, v_a_1871_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_);
if (lean_ptr_tag(v___x_1880_) == 0)
{
lean_object* v_a_1881_; lean_object* v___x_1883_; uint8_t v_isShared_1884_; uint8_t v_isSharedCheck_1894_; 
v_a_1881_ = lean_ctor_get(v___x_1880_, 0);
v_isSharedCheck_1894_ = !lean_is_exclusive(v___x_1880_);
if (v_isSharedCheck_1894_ == 0)
{
v___x_1883_ = v___x_1880_;
v_isShared_1884_ = v_isSharedCheck_1894_;
goto v_resetjp_1882_;
}
else
{
lean_inc(v_a_1881_);
lean_dec(v___x_1880_);
v___x_1883_ = lean_box(0);
v_isShared_1884_ = v_isSharedCheck_1894_;
goto v_resetjp_1882_;
}
v_resetjp_1882_:
{
lean_object* v_conflict_x3f_1885_; 
v_conflict_x3f_1885_ = lean_ctor_get(v_a_1881_, 36);
lean_inc(v_conflict_x3f_1885_);
lean_dec(v_a_1881_);
if (!lean_is_scalar(v_conflict_x3f_1885_))
{
uint8_t v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1892_; 
lean_dec_ref_known(v_conflict_x3f_1885_, 1);
lean_dec(v_a_1878_);
v___x_1889_ = 1;
v___x_1890_ = lean_box(v___x_1889_);
if (v_isShared_1884_ == 0)
{
lean_ctor_set(v___x_1883_, 0, v___x_1890_);
v___x_1892_ = v___x_1883_;
goto v_reusejp_1891_;
}
else
{
lean_object* v_reuseFailAlloc_1893_; 
v_reuseFailAlloc_1893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1893_, 0, v___x_1890_);
v___x_1892_ = v_reuseFailAlloc_1893_;
goto v_reusejp_1891_;
}
v_reusejp_1891_:
{
return v___x_1892_;
}
}
else
{
lean_object* v___x_1887_; 
if (v_isShared_1884_ == 0)
{
lean_ctor_set(v___x_1883_, 0, v_a_1878_);
v___x_1887_ = v___x_1883_;
goto v_reusejp_1886_;
}
else
{
lean_object* v_reuseFailAlloc_1888_; 
v_reuseFailAlloc_1888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1888_, 0, v_a_1878_);
v___x_1887_ = v_reuseFailAlloc_1888_;
goto v_reusejp_1886_;
}
v_reusejp_1886_:
{
return v___x_1887_;
}
}
}
}
else
{
lean_object* v_a_1895_; lean_object* v___x_1897_; uint8_t v_isShared_1898_; uint8_t v_isSharedCheck_1902_; 
lean_dec(v_a_1878_);
v_a_1895_ = lean_ctor_get(v___x_1880_, 0);
v_isSharedCheck_1902_ = !lean_is_exclusive(v___x_1880_);
if (v_isSharedCheck_1902_ == 0)
{
v___x_1897_ = v___x_1880_;
v_isShared_1898_ = v_isSharedCheck_1902_;
goto v_resetjp_1896_;
}
else
{
lean_inc(v_a_1895_);
lean_dec(v___x_1880_);
v___x_1897_ = lean_box(0);
v_isShared_1898_ = v_isSharedCheck_1902_;
goto v_resetjp_1896_;
}
v_resetjp_1896_:
{
lean_object* v___x_1900_; 
if (v_isShared_1898_ == 0)
{
v___x_1900_ = v___x_1897_;
goto v_reusejp_1899_;
}
else
{
lean_object* v_reuseFailAlloc_1901_; 
v_reuseFailAlloc_1901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1901_, 0, v_a_1895_);
v___x_1900_ = v_reuseFailAlloc_1901_;
goto v_reusejp_1899_;
}
v_reusejp_1899_:
{
return v___x_1900_;
}
}
}
}
else
{
return v___x_1877_;
}
}
else
{
return v___x_1877_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_inconsistent___boxed(lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_, lean_object* v_a_1909_, lean_object* v_a_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_){
_start:
{
lean_object* v_res_1915_; 
v_res_1915_ = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_, v_a_1910_, v_a_1911_, v_a_1912_, v_a_1913_);
lean_dec(v_a_1913_);
lean_dec_ref(v_a_1912_);
lean_dec(v_a_1911_);
lean_dec_ref(v_a_1910_);
lean_dec(v_a_1909_);
lean_dec_ref(v_a_1908_);
lean_dec(v_a_1907_);
lean_dec_ref(v_a_1906_);
lean_dec(v_a_1905_);
lean_dec(v_a_1904_);
lean_dec(v_a_1903_);
return v_res_1915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_eliminated(lean_object* v_x_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_, lean_object* v_a_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_){
_start:
{
lean_object* v___x_1929_; lean_object* v___x_1930_; 
v___x_1929_ = lean_box(0);
v___x_1930_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_, v_a_1923_, v_a_1924_, v_a_1925_, v_a_1926_, v_a_1927_);
if (lean_ptr_tag(v___x_1930_) == 0)
{
lean_object* v_a_1931_; lean_object* v___x_1933_; uint8_t v_isShared_1934_; uint8_t v_isSharedCheck_1952_; 
v_a_1931_ = lean_ctor_get(v___x_1930_, 0);
v_isSharedCheck_1952_ = !lean_is_exclusive(v___x_1930_);
if (v_isSharedCheck_1952_ == 0)
{
v___x_1933_ = v___x_1930_;
v_isShared_1934_ = v_isSharedCheck_1952_;
goto v_resetjp_1932_;
}
else
{
lean_inc(v_a_1931_);
lean_dec(v___x_1930_);
v___x_1933_ = lean_box(0);
v_isShared_1934_ = v_isSharedCheck_1952_;
goto v_resetjp_1932_;
}
v_resetjp_1932_:
{
lean_object* v___y_1936_; lean_object* v_elimEqs_1947_; lean_object* v_size_1948_; uint8_t v___x_1949_; 
v_elimEqs_1947_ = lean_ctor_get(v_a_1931_, 38);
lean_inc_ref(v_elimEqs_1947_);
lean_dec(v_a_1931_);
v_size_1948_ = lean_ctor_get(v_elimEqs_1947_, 2);
v___x_1949_ = lean_nat_dec_lt(v_x_1916_, v_size_1948_);
if (v___x_1949_ == 0)
{
lean_object* v___x_1950_; 
lean_dec_ref(v_elimEqs_1947_);
v___x_1950_ = l_outOfBounds___redArg(v___x_1929_);
v___y_1936_ = v___x_1950_;
goto v___jp_1935_;
}
else
{
lean_object* v___x_1951_; 
v___x_1951_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1929_, v_elimEqs_1947_, v_x_1916_);
lean_dec_ref(v_elimEqs_1947_);
v___y_1936_ = v___x_1951_;
goto v___jp_1935_;
}
v___jp_1935_:
{
if (!lean_is_scalar(v___y_1936_))
{
uint8_t v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1945_; 
lean_dec_ref_known(v___y_1936_, 1);
v___x_1942_ = 1;
v___x_1943_ = lean_box(v___x_1942_);
if (v_isShared_1934_ == 0)
{
lean_ctor_set(v___x_1933_, 0, v___x_1943_);
v___x_1945_ = v___x_1933_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v___x_1943_);
v___x_1945_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
return v___x_1945_;
}
}
else
{
uint8_t v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1940_; 
v___x_1937_ = 0;
v___x_1938_ = lean_box(v___x_1937_);
if (v_isShared_1934_ == 0)
{
lean_ctor_set(v___x_1933_, 0, v___x_1938_);
v___x_1940_ = v___x_1933_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_1941_; 
v_reuseFailAlloc_1941_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1941_, 0, v___x_1938_);
v___x_1940_ = v_reuseFailAlloc_1941_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
return v___x_1940_;
}
}
}
}
}
else
{
lean_object* v_a_1953_; lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1960_; 
v_a_1953_ = lean_ctor_get(v___x_1930_, 0);
v_isSharedCheck_1960_ = !lean_is_exclusive(v___x_1930_);
if (v_isSharedCheck_1960_ == 0)
{
v___x_1955_ = v___x_1930_;
v_isShared_1956_ = v_isSharedCheck_1960_;
goto v_resetjp_1954_;
}
else
{
lean_inc(v_a_1953_);
lean_dec(v___x_1930_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1960_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
lean_object* v___x_1958_; 
if (v_isShared_1956_ == 0)
{
v___x_1958_ = v___x_1955_;
goto v_reusejp_1957_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v_a_1953_);
v___x_1958_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1957_;
}
v_reusejp_1957_:
{
return v___x_1958_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_eliminated___boxed(lean_object* v_x_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_){
_start:
{
lean_object* v_res_1974_; 
v_res_1974_ = l_Lean_Meta_Grind_Arith_Linear_eliminated(v_x_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_, v_a_1969_, v_a_1970_, v_a_1971_, v_a_1972_);
lean_dec(v_a_1972_);
lean_dec_ref(v_a_1971_);
lean_dec(v_a_1970_);
lean_dec_ref(v_a_1969_);
lean_dec(v_a_1968_);
lean_dec_ref(v_a_1967_);
lean_dec(v_a_1966_);
lean_dec_ref(v_a_1965_);
lean_dec(v_a_1964_);
lean_dec(v_a_1963_);
lean_dec(v_a_1962_);
lean_dec(v_x_1961_);
return v_res_1974_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOccursOf(lean_object* v_x_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_, lean_object* v_a_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_){
_start:
{
lean_object* v___x_1988_; 
v___x_1988_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_, v_a_1981_, v_a_1982_, v_a_1983_, v_a_1984_, v_a_1985_, v_a_1986_);
if (lean_ptr_tag(v___x_1988_) == 0)
{
lean_object* v_a_1989_; lean_object* v___x_1991_; uint8_t v_isShared_1992_; uint8_t v_isSharedCheck_2005_; 
v_a_1989_ = lean_ctor_get(v___x_1988_, 0);
v_isSharedCheck_2005_ = !lean_is_exclusive(v___x_1988_);
if (v_isSharedCheck_2005_ == 0)
{
v___x_1991_ = v___x_1988_;
v_isShared_1992_ = v_isSharedCheck_2005_;
goto v_resetjp_1990_;
}
else
{
lean_inc(v_a_1989_);
lean_dec(v___x_1988_);
v___x_1991_ = lean_box(0);
v_isShared_1992_ = v_isSharedCheck_2005_;
goto v_resetjp_1990_;
}
v_resetjp_1990_:
{
lean_object* v_occurs_1993_; lean_object* v_size_1994_; lean_object* v___x_1995_; uint8_t v___x_1996_; 
v_occurs_1993_ = lean_ctor_get(v_a_1989_, 40);
lean_inc_ref(v_occurs_1993_);
lean_dec(v_a_1989_);
v_size_1994_ = lean_ctor_get(v_occurs_1993_, 2);
v___x_1995_ = lean_box(1);
v___x_1996_ = lean_nat_dec_lt(v_x_1975_, v_size_1994_);
if (v___x_1996_ == 0)
{
lean_object* v___x_1997_; lean_object* v___x_1999_; 
lean_dec_ref(v_occurs_1993_);
v___x_1997_ = l_outOfBounds___redArg(v___x_1995_);
if (v_isShared_1992_ == 0)
{
lean_ctor_set(v___x_1991_, 0, v___x_1997_);
v___x_1999_ = v___x_1991_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2000_; 
v_reuseFailAlloc_2000_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2000_, 0, v___x_1997_);
v___x_1999_ = v_reuseFailAlloc_2000_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
return v___x_1999_;
}
}
else
{
lean_object* v___x_2001_; lean_object* v___x_2003_; 
v___x_2001_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1995_, v_occurs_1993_, v_x_1975_);
lean_dec_ref(v_occurs_1993_);
if (v_isShared_1992_ == 0)
{
lean_ctor_set(v___x_1991_, 0, v___x_2001_);
v___x_2003_ = v___x_1991_;
goto v_reusejp_2002_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v___x_2001_);
v___x_2003_ = v_reuseFailAlloc_2004_;
goto v_reusejp_2002_;
}
v_reusejp_2002_:
{
return v___x_2003_;
}
}
}
}
else
{
lean_object* v_a_2006_; lean_object* v___x_2008_; uint8_t v_isShared_2009_; uint8_t v_isSharedCheck_2013_; 
v_a_2006_ = lean_ctor_get(v___x_1988_, 0);
v_isSharedCheck_2013_ = !lean_is_exclusive(v___x_1988_);
if (v_isSharedCheck_2013_ == 0)
{
v___x_2008_ = v___x_1988_;
v_isShared_2009_ = v_isSharedCheck_2013_;
goto v_resetjp_2007_;
}
else
{
lean_inc(v_a_2006_);
lean_dec(v___x_1988_);
v___x_2008_ = lean_box(0);
v_isShared_2009_ = v_isSharedCheck_2013_;
goto v_resetjp_2007_;
}
v_resetjp_2007_:
{
lean_object* v___x_2011_; 
if (v_isShared_2009_ == 0)
{
v___x_2011_ = v___x_2008_;
goto v_reusejp_2010_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v_a_2006_);
v___x_2011_ = v_reuseFailAlloc_2012_;
goto v_reusejp_2010_;
}
v_reusejp_2010_:
{
return v___x_2011_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOccursOf___boxed(lean_object* v_x_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_, lean_object* v_a_2017_, lean_object* v_a_2018_, lean_object* v_a_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_){
_start:
{
lean_object* v_res_2027_; 
v_res_2027_ = l_Lean_Meta_Grind_Arith_Linear_getOccursOf(v_x_2014_, v_a_2015_, v_a_2016_, v_a_2017_, v_a_2018_, v_a_2019_, v_a_2020_, v_a_2021_, v_a_2022_, v_a_2023_, v_a_2024_, v_a_2025_);
lean_dec(v_a_2025_);
lean_dec_ref(v_a_2024_);
lean_dec(v_a_2023_);
lean_dec_ref(v_a_2022_);
lean_dec(v_a_2021_);
lean_dec_ref(v_a_2020_);
lean_dec(v_a_2019_);
lean_dec_ref(v_a_2018_);
lean_dec(v_a_2017_);
lean_dec(v_a_2016_);
lean_dec(v_a_2015_);
lean_dec(v_x_2014_);
return v_res_2027_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(lean_object* v_k_2028_, lean_object* v_t_2029_){
_start:
{
if (!lean_is_scalar(v_t_2029_))
{
lean_object* v_k_2030_; lean_object* v_l_2031_; lean_object* v_r_2032_; uint8_t v___x_2033_; 
v_k_2030_ = lean_ctor_get(v_t_2029_, 1);
v_l_2031_ = lean_ctor_get(v_t_2029_, 3);
v_r_2032_ = lean_ctor_get(v_t_2029_, 4);
v___x_2033_ = lean_nat_dec_lt(v_k_2028_, v_k_2030_);
if (v___x_2033_ == 0)
{
uint8_t v___x_2034_; 
v___x_2034_ = lean_nat_dec_eq(v_k_2028_, v_k_2030_);
if (v___x_2034_ == 0)
{
v_t_2029_ = v_r_2032_;
goto _start;
}
else
{
return v___x_2034_;
}
}
else
{
v_t_2029_ = v_l_2031_;
goto _start;
}
}
else
{
uint8_t v___x_2037_; 
v___x_2037_ = 0;
return v___x_2037_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg___boxed(lean_object* v_k_2038_, lean_object* v_t_2039_){
_start:
{
uint8_t v_res_2040_; lean_object* v_r_2041_; 
v_res_2040_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_k_2038_, v_t_2039_);
lean_dec(v_t_2039_);
lean_dec(v_k_2038_);
v_r_2041_ = lean_box(v_res_2040_);
return v_r_2041_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(lean_object* v_k_2042_, lean_object* v_v_2043_, lean_object* v_t_2044_){
_start:
{
if (!lean_is_scalar(v_t_2044_))
{
lean_object* v_size_2045_; lean_object* v_k_2046_; lean_object* v_v_2047_; lean_object* v_l_2048_; lean_object* v_r_2049_; lean_object* v___x_2051_; uint8_t v_isShared_2052_; uint8_t v_isSharedCheck_2330_; 
v_size_2045_ = lean_ctor_get(v_t_2044_, 0);
v_k_2046_ = lean_ctor_get(v_t_2044_, 1);
v_v_2047_ = lean_ctor_get(v_t_2044_, 2);
v_l_2048_ = lean_ctor_get(v_t_2044_, 3);
v_r_2049_ = lean_ctor_get(v_t_2044_, 4);
v_isSharedCheck_2330_ = !lean_is_exclusive(v_t_2044_);
if (v_isSharedCheck_2330_ == 0)
{
v___x_2051_ = v_t_2044_;
v_isShared_2052_ = v_isSharedCheck_2330_;
goto v_resetjp_2050_;
}
else
{
lean_inc(v_r_2049_);
lean_inc(v_l_2048_);
lean_inc(v_v_2047_);
lean_inc(v_k_2046_);
lean_inc(v_size_2045_);
lean_dec(v_t_2044_);
v___x_2051_ = lean_box(0);
v_isShared_2052_ = v_isSharedCheck_2330_;
goto v_resetjp_2050_;
}
v_resetjp_2050_:
{
uint8_t v___x_2053_; 
v___x_2053_ = lean_nat_dec_lt(v_k_2042_, v_k_2046_);
if (v___x_2053_ == 0)
{
uint8_t v___x_2054_; 
v___x_2054_ = lean_nat_dec_eq(v_k_2042_, v_k_2046_);
if (v___x_2054_ == 0)
{
lean_object* v_impl_2055_; lean_object* v___x_2056_; 
lean_dec(v_size_2045_);
v_impl_2055_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_k_2042_, v_v_2043_, v_r_2049_);
v___x_2056_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_2048_))
{
lean_object* v_size_2057_; lean_object* v_size_2058_; lean_object* v_k_2059_; lean_object* v_v_2060_; lean_object* v_l_2061_; lean_object* v_r_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; uint8_t v___x_2065_; 
v_size_2057_ = lean_ctor_get(v_l_2048_, 0);
v_size_2058_ = lean_ctor_get(v_impl_2055_, 0);
v_k_2059_ = lean_ctor_get(v_impl_2055_, 1);
v_v_2060_ = lean_ctor_get(v_impl_2055_, 2);
v_l_2061_ = lean_ctor_get(v_impl_2055_, 3);
lean_inc(v_l_2061_);
v_r_2062_ = lean_ctor_get(v_impl_2055_, 4);
v___x_2063_ = lean_unsigned_to_nat(3u);
v___x_2064_ = lean_nat_mul(v___x_2063_, v_size_2057_);
v___x_2065_ = lean_nat_dec_lt(v___x_2064_, v_size_2058_);
lean_dec(v___x_2064_);
if (v___x_2065_ == 0)
{
lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2069_; 
lean_dec(v_l_2061_);
v___x_2066_ = lean_nat_add(v___x_2056_, v_size_2057_);
v___x_2067_ = lean_nat_add(v___x_2066_, v_size_2058_);
lean_dec(v___x_2066_);
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 4, v_impl_2055_);
lean_ctor_set(v___x_2051_, 0, v___x_2067_);
v___x_2069_ = v___x_2051_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v___x_2067_);
lean_ctor_set(v_reuseFailAlloc_2070_, 1, v_k_2046_);
lean_ctor_set(v_reuseFailAlloc_2070_, 2, v_v_2047_);
lean_ctor_set(v_reuseFailAlloc_2070_, 3, v_l_2048_);
lean_ctor_set(v_reuseFailAlloc_2070_, 4, v_impl_2055_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
return v___x_2069_;
}
}
else
{
lean_object* v___x_2072_; uint8_t v_isShared_2073_; uint8_t v_isSharedCheck_2134_; 
lean_inc(v_r_2062_);
lean_inc(v_v_2060_);
lean_inc(v_k_2059_);
lean_inc(v_size_2058_);
v_isSharedCheck_2134_ = !lean_is_exclusive(v_impl_2055_);
if (v_isSharedCheck_2134_ == 0)
{
lean_object* v_unused_2135_; lean_object* v_unused_2136_; lean_object* v_unused_2137_; lean_object* v_unused_2138_; lean_object* v_unused_2139_; 
v_unused_2135_ = lean_ctor_get(v_impl_2055_, 4);
lean_dec(v_unused_2135_);
v_unused_2136_ = lean_ctor_get(v_impl_2055_, 3);
lean_dec(v_unused_2136_);
v_unused_2137_ = lean_ctor_get(v_impl_2055_, 2);
lean_dec(v_unused_2137_);
v_unused_2138_ = lean_ctor_get(v_impl_2055_, 1);
lean_dec(v_unused_2138_);
v_unused_2139_ = lean_ctor_get(v_impl_2055_, 0);
lean_dec(v_unused_2139_);
v___x_2072_ = v_impl_2055_;
v_isShared_2073_ = v_isSharedCheck_2134_;
goto v_resetjp_2071_;
}
else
{
lean_dec(v_impl_2055_);
v___x_2072_ = lean_box(0);
v_isShared_2073_ = v_isSharedCheck_2134_;
goto v_resetjp_2071_;
}
v_resetjp_2071_:
{
lean_object* v_size_2074_; lean_object* v_k_2075_; lean_object* v_v_2076_; lean_object* v_l_2077_; lean_object* v_r_2078_; lean_object* v_size_2079_; lean_object* v___x_2080_; lean_object* v___x_2081_; uint8_t v___x_2082_; 
v_size_2074_ = lean_ctor_get(v_l_2061_, 0);
v_k_2075_ = lean_ctor_get(v_l_2061_, 1);
v_v_2076_ = lean_ctor_get(v_l_2061_, 2);
v_l_2077_ = lean_ctor_get(v_l_2061_, 3);
v_r_2078_ = lean_ctor_get(v_l_2061_, 4);
v_size_2079_ = lean_ctor_get(v_r_2062_, 0);
v___x_2080_ = lean_unsigned_to_nat(2u);
v___x_2081_ = lean_nat_mul(v___x_2080_, v_size_2079_);
v___x_2082_ = lean_nat_dec_lt(v_size_2074_, v___x_2081_);
lean_dec(v___x_2081_);
if (v___x_2082_ == 0)
{
lean_object* v___x_2084_; uint8_t v_isShared_2085_; uint8_t v_isSharedCheck_2110_; 
lean_inc(v_r_2078_);
lean_inc(v_l_2077_);
lean_inc(v_v_2076_);
lean_inc(v_k_2075_);
v_isSharedCheck_2110_ = !lean_is_exclusive(v_l_2061_);
if (v_isSharedCheck_2110_ == 0)
{
lean_object* v_unused_2111_; lean_object* v_unused_2112_; lean_object* v_unused_2113_; lean_object* v_unused_2114_; lean_object* v_unused_2115_; 
v_unused_2111_ = lean_ctor_get(v_l_2061_, 4);
lean_dec(v_unused_2111_);
v_unused_2112_ = lean_ctor_get(v_l_2061_, 3);
lean_dec(v_unused_2112_);
v_unused_2113_ = lean_ctor_get(v_l_2061_, 2);
lean_dec(v_unused_2113_);
v_unused_2114_ = lean_ctor_get(v_l_2061_, 1);
lean_dec(v_unused_2114_);
v_unused_2115_ = lean_ctor_get(v_l_2061_, 0);
lean_dec(v_unused_2115_);
v___x_2084_ = v_l_2061_;
v_isShared_2085_ = v_isSharedCheck_2110_;
goto v_resetjp_2083_;
}
else
{
lean_dec(v_l_2061_);
v___x_2084_ = lean_box(0);
v_isShared_2085_ = v_isSharedCheck_2110_;
goto v_resetjp_2083_;
}
v_resetjp_2083_:
{
lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___y_2089_; lean_object* v___y_2090_; lean_object* v___y_2091_; lean_object* v___y_2100_; 
v___x_2086_ = lean_nat_add(v___x_2056_, v_size_2057_);
v___x_2087_ = lean_nat_add(v___x_2086_, v_size_2058_);
lean_dec(v_size_2058_);
if (!lean_is_scalar(v_l_2077_))
{
lean_object* v_size_2108_; 
v_size_2108_ = lean_ctor_get(v_l_2077_, 0);
lean_inc(v_size_2108_);
v___y_2100_ = v_size_2108_;
goto v___jp_2099_;
}
else
{
lean_object* v___x_2109_; 
v___x_2109_ = lean_unsigned_to_nat(0u);
v___y_2100_ = v___x_2109_;
goto v___jp_2099_;
}
v___jp_2088_:
{
lean_object* v___x_2092_; lean_object* v___x_2094_; 
v___x_2092_ = lean_nat_add(v___y_2089_, v___y_2091_);
lean_dec(v___y_2091_);
lean_dec(v___y_2089_);
if (v_isShared_2085_ == 0)
{
lean_ctor_set(v___x_2084_, 4, v_r_2062_);
lean_ctor_set(v___x_2084_, 3, v_r_2078_);
lean_ctor_set(v___x_2084_, 2, v_v_2060_);
lean_ctor_set(v___x_2084_, 1, v_k_2059_);
lean_ctor_set(v___x_2084_, 0, v___x_2092_);
v___x_2094_ = v___x_2084_;
goto v_reusejp_2093_;
}
else
{
lean_object* v_reuseFailAlloc_2098_; 
v_reuseFailAlloc_2098_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2098_, 0, v___x_2092_);
lean_ctor_set(v_reuseFailAlloc_2098_, 1, v_k_2059_);
lean_ctor_set(v_reuseFailAlloc_2098_, 2, v_v_2060_);
lean_ctor_set(v_reuseFailAlloc_2098_, 3, v_r_2078_);
lean_ctor_set(v_reuseFailAlloc_2098_, 4, v_r_2062_);
v___x_2094_ = v_reuseFailAlloc_2098_;
goto v_reusejp_2093_;
}
v_reusejp_2093_:
{
lean_object* v___x_2096_; 
if (v_isShared_2073_ == 0)
{
lean_ctor_set(v___x_2072_, 4, v___x_2094_);
lean_ctor_set(v___x_2072_, 3, v___y_2090_);
lean_ctor_set(v___x_2072_, 2, v_v_2076_);
lean_ctor_set(v___x_2072_, 1, v_k_2075_);
lean_ctor_set(v___x_2072_, 0, v___x_2087_);
v___x_2096_ = v___x_2072_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v___x_2087_);
lean_ctor_set(v_reuseFailAlloc_2097_, 1, v_k_2075_);
lean_ctor_set(v_reuseFailAlloc_2097_, 2, v_v_2076_);
lean_ctor_set(v_reuseFailAlloc_2097_, 3, v___y_2090_);
lean_ctor_set(v_reuseFailAlloc_2097_, 4, v___x_2094_);
v___x_2096_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
return v___x_2096_;
}
}
}
v___jp_2099_:
{
lean_object* v___x_2101_; lean_object* v___x_2103_; 
v___x_2101_ = lean_nat_add(v___x_2086_, v___y_2100_);
lean_dec(v___y_2100_);
lean_dec(v___x_2086_);
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 4, v_l_2077_);
lean_ctor_set(v___x_2051_, 0, v___x_2101_);
v___x_2103_ = v___x_2051_;
goto v_reusejp_2102_;
}
else
{
lean_object* v_reuseFailAlloc_2107_; 
v_reuseFailAlloc_2107_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2107_, 0, v___x_2101_);
lean_ctor_set(v_reuseFailAlloc_2107_, 1, v_k_2046_);
lean_ctor_set(v_reuseFailAlloc_2107_, 2, v_v_2047_);
lean_ctor_set(v_reuseFailAlloc_2107_, 3, v_l_2048_);
lean_ctor_set(v_reuseFailAlloc_2107_, 4, v_l_2077_);
v___x_2103_ = v_reuseFailAlloc_2107_;
goto v_reusejp_2102_;
}
v_reusejp_2102_:
{
lean_object* v___x_2104_; 
v___x_2104_ = lean_nat_add(v___x_2056_, v_size_2079_);
if (!lean_is_scalar(v_r_2078_))
{
lean_object* v_size_2105_; 
v_size_2105_ = lean_ctor_get(v_r_2078_, 0);
lean_inc(v_size_2105_);
v___y_2089_ = v___x_2104_;
v___y_2090_ = v___x_2103_;
v___y_2091_ = v_size_2105_;
goto v___jp_2088_;
}
else
{
lean_object* v___x_2106_; 
v___x_2106_ = lean_unsigned_to_nat(0u);
v___y_2089_ = v___x_2104_;
v___y_2090_ = v___x_2103_;
v___y_2091_ = v___x_2106_;
goto v___jp_2088_;
}
}
}
}
}
else
{
lean_object* v___x_2116_; lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2120_; 
lean_del_object(v___x_2051_);
v___x_2116_ = lean_nat_add(v___x_2056_, v_size_2057_);
v___x_2117_ = lean_nat_add(v___x_2116_, v_size_2058_);
lean_dec(v_size_2058_);
v___x_2118_ = lean_nat_add(v___x_2116_, v_size_2074_);
lean_dec(v___x_2116_);
lean_inc_ref(v_l_2048_);
if (v_isShared_2073_ == 0)
{
lean_ctor_set(v___x_2072_, 4, v_l_2061_);
lean_ctor_set(v___x_2072_, 3, v_l_2048_);
lean_ctor_set(v___x_2072_, 2, v_v_2047_);
lean_ctor_set(v___x_2072_, 1, v_k_2046_);
lean_ctor_set(v___x_2072_, 0, v___x_2118_);
v___x_2120_ = v___x_2072_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2133_; 
v_reuseFailAlloc_2133_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2133_, 0, v___x_2118_);
lean_ctor_set(v_reuseFailAlloc_2133_, 1, v_k_2046_);
lean_ctor_set(v_reuseFailAlloc_2133_, 2, v_v_2047_);
lean_ctor_set(v_reuseFailAlloc_2133_, 3, v_l_2048_);
lean_ctor_set(v_reuseFailAlloc_2133_, 4, v_l_2061_);
v___x_2120_ = v_reuseFailAlloc_2133_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
lean_object* v___x_2122_; uint8_t v_isShared_2123_; uint8_t v_isSharedCheck_2127_; 
v_isSharedCheck_2127_ = !lean_is_exclusive(v_l_2048_);
if (v_isSharedCheck_2127_ == 0)
{
lean_object* v_unused_2128_; lean_object* v_unused_2129_; lean_object* v_unused_2130_; lean_object* v_unused_2131_; lean_object* v_unused_2132_; 
v_unused_2128_ = lean_ctor_get(v_l_2048_, 4);
lean_dec(v_unused_2128_);
v_unused_2129_ = lean_ctor_get(v_l_2048_, 3);
lean_dec(v_unused_2129_);
v_unused_2130_ = lean_ctor_get(v_l_2048_, 2);
lean_dec(v_unused_2130_);
v_unused_2131_ = lean_ctor_get(v_l_2048_, 1);
lean_dec(v_unused_2131_);
v_unused_2132_ = lean_ctor_get(v_l_2048_, 0);
lean_dec(v_unused_2132_);
v___x_2122_ = v_l_2048_;
v_isShared_2123_ = v_isSharedCheck_2127_;
goto v_resetjp_2121_;
}
else
{
lean_dec(v_l_2048_);
v___x_2122_ = lean_box(0);
v_isShared_2123_ = v_isSharedCheck_2127_;
goto v_resetjp_2121_;
}
v_resetjp_2121_:
{
lean_object* v___x_2125_; 
if (v_isShared_2123_ == 0)
{
lean_ctor_set(v___x_2122_, 4, v_r_2062_);
lean_ctor_set(v___x_2122_, 3, v___x_2120_);
lean_ctor_set(v___x_2122_, 2, v_v_2060_);
lean_ctor_set(v___x_2122_, 1, v_k_2059_);
lean_ctor_set(v___x_2122_, 0, v___x_2117_);
v___x_2125_ = v___x_2122_;
goto v_reusejp_2124_;
}
else
{
lean_object* v_reuseFailAlloc_2126_; 
v_reuseFailAlloc_2126_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2126_, 0, v___x_2117_);
lean_ctor_set(v_reuseFailAlloc_2126_, 1, v_k_2059_);
lean_ctor_set(v_reuseFailAlloc_2126_, 2, v_v_2060_);
lean_ctor_set(v_reuseFailAlloc_2126_, 3, v___x_2120_);
lean_ctor_set(v_reuseFailAlloc_2126_, 4, v_r_2062_);
v___x_2125_ = v_reuseFailAlloc_2126_;
goto v_reusejp_2124_;
}
v_reusejp_2124_:
{
return v___x_2125_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2140_; 
v_l_2140_ = lean_ctor_get(v_impl_2055_, 3);
lean_inc(v_l_2140_);
if (!lean_is_scalar(v_l_2140_))
{
lean_object* v_r_2141_; lean_object* v_k_2142_; lean_object* v_v_2143_; lean_object* v___x_2145_; uint8_t v_isShared_2146_; uint8_t v_isSharedCheck_2166_; 
v_r_2141_ = lean_ctor_get(v_impl_2055_, 4);
v_k_2142_ = lean_ctor_get(v_impl_2055_, 1);
v_v_2143_ = lean_ctor_get(v_impl_2055_, 2);
v_isSharedCheck_2166_ = !lean_is_exclusive(v_impl_2055_);
if (v_isSharedCheck_2166_ == 0)
{
lean_object* v_unused_2167_; lean_object* v_unused_2168_; 
v_unused_2167_ = lean_ctor_get(v_impl_2055_, 3);
lean_dec(v_unused_2167_);
v_unused_2168_ = lean_ctor_get(v_impl_2055_, 0);
lean_dec(v_unused_2168_);
v___x_2145_ = v_impl_2055_;
v_isShared_2146_ = v_isSharedCheck_2166_;
goto v_resetjp_2144_;
}
else
{
lean_inc(v_r_2141_);
lean_inc(v_v_2143_);
lean_inc(v_k_2142_);
lean_dec(v_impl_2055_);
v___x_2145_ = lean_box(0);
v_isShared_2146_ = v_isSharedCheck_2166_;
goto v_resetjp_2144_;
}
v_resetjp_2144_:
{
lean_object* v_k_2147_; lean_object* v_v_2148_; lean_object* v___x_2150_; uint8_t v_isShared_2151_; uint8_t v_isSharedCheck_2162_; 
v_k_2147_ = lean_ctor_get(v_l_2140_, 1);
v_v_2148_ = lean_ctor_get(v_l_2140_, 2);
v_isSharedCheck_2162_ = !lean_is_exclusive(v_l_2140_);
if (v_isSharedCheck_2162_ == 0)
{
lean_object* v_unused_2163_; lean_object* v_unused_2164_; lean_object* v_unused_2165_; 
v_unused_2163_ = lean_ctor_get(v_l_2140_, 4);
lean_dec(v_unused_2163_);
v_unused_2164_ = lean_ctor_get(v_l_2140_, 3);
lean_dec(v_unused_2164_);
v_unused_2165_ = lean_ctor_get(v_l_2140_, 0);
lean_dec(v_unused_2165_);
v___x_2150_ = v_l_2140_;
v_isShared_2151_ = v_isSharedCheck_2162_;
goto v_resetjp_2149_;
}
else
{
lean_inc(v_v_2148_);
lean_inc(v_k_2147_);
lean_dec(v_l_2140_);
v___x_2150_ = lean_box(0);
v_isShared_2151_ = v_isSharedCheck_2162_;
goto v_resetjp_2149_;
}
v_resetjp_2149_:
{
lean_object* v___x_2152_; lean_object* v___x_2154_; 
v___x_2152_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2141_, 2);
if (v_isShared_2151_ == 0)
{
lean_ctor_set(v___x_2150_, 4, v_r_2141_);
lean_ctor_set(v___x_2150_, 3, v_r_2141_);
lean_ctor_set(v___x_2150_, 2, v_v_2047_);
lean_ctor_set(v___x_2150_, 1, v_k_2046_);
lean_ctor_set(v___x_2150_, 0, v___x_2056_);
v___x_2154_ = v___x_2150_;
goto v_reusejp_2153_;
}
else
{
lean_object* v_reuseFailAlloc_2161_; 
v_reuseFailAlloc_2161_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2161_, 0, v___x_2056_);
lean_ctor_set(v_reuseFailAlloc_2161_, 1, v_k_2046_);
lean_ctor_set(v_reuseFailAlloc_2161_, 2, v_v_2047_);
lean_ctor_set(v_reuseFailAlloc_2161_, 3, v_r_2141_);
lean_ctor_set(v_reuseFailAlloc_2161_, 4, v_r_2141_);
v___x_2154_ = v_reuseFailAlloc_2161_;
goto v_reusejp_2153_;
}
v_reusejp_2153_:
{
lean_object* v___x_2156_; 
lean_inc(v_r_2141_);
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 3, v_r_2141_);
lean_ctor_set(v___x_2145_, 0, v___x_2056_);
v___x_2156_ = v___x_2145_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2160_; 
v_reuseFailAlloc_2160_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2160_, 0, v___x_2056_);
lean_ctor_set(v_reuseFailAlloc_2160_, 1, v_k_2142_);
lean_ctor_set(v_reuseFailAlloc_2160_, 2, v_v_2143_);
lean_ctor_set(v_reuseFailAlloc_2160_, 3, v_r_2141_);
lean_ctor_set(v_reuseFailAlloc_2160_, 4, v_r_2141_);
v___x_2156_ = v_reuseFailAlloc_2160_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
lean_object* v___x_2158_; 
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 4, v___x_2156_);
lean_ctor_set(v___x_2051_, 3, v___x_2154_);
lean_ctor_set(v___x_2051_, 2, v_v_2148_);
lean_ctor_set(v___x_2051_, 1, v_k_2147_);
lean_ctor_set(v___x_2051_, 0, v___x_2152_);
v___x_2158_ = v___x_2051_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v___x_2152_);
lean_ctor_set(v_reuseFailAlloc_2159_, 1, v_k_2147_);
lean_ctor_set(v_reuseFailAlloc_2159_, 2, v_v_2148_);
lean_ctor_set(v_reuseFailAlloc_2159_, 3, v___x_2154_);
lean_ctor_set(v_reuseFailAlloc_2159_, 4, v___x_2156_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
return v___x_2158_;
}
}
}
}
}
}
else
{
lean_object* v_r_2169_; 
v_r_2169_ = lean_ctor_get(v_impl_2055_, 4);
lean_inc(v_r_2169_);
if (!lean_is_scalar(v_r_2169_))
{
lean_object* v_k_2170_; lean_object* v_v_2171_; lean_object* v___x_2173_; uint8_t v_isShared_2174_; uint8_t v_isSharedCheck_2182_; 
v_k_2170_ = lean_ctor_get(v_impl_2055_, 1);
v_v_2171_ = lean_ctor_get(v_impl_2055_, 2);
v_isSharedCheck_2182_ = !lean_is_exclusive(v_impl_2055_);
if (v_isSharedCheck_2182_ == 0)
{
lean_object* v_unused_2183_; lean_object* v_unused_2184_; lean_object* v_unused_2185_; 
v_unused_2183_ = lean_ctor_get(v_impl_2055_, 4);
lean_dec(v_unused_2183_);
v_unused_2184_ = lean_ctor_get(v_impl_2055_, 3);
lean_dec(v_unused_2184_);
v_unused_2185_ = lean_ctor_get(v_impl_2055_, 0);
lean_dec(v_unused_2185_);
v___x_2173_ = v_impl_2055_;
v_isShared_2174_ = v_isSharedCheck_2182_;
goto v_resetjp_2172_;
}
else
{
lean_inc(v_v_2171_);
lean_inc(v_k_2170_);
lean_dec(v_impl_2055_);
v___x_2173_ = lean_box(0);
v_isShared_2174_ = v_isSharedCheck_2182_;
goto v_resetjp_2172_;
}
v_resetjp_2172_:
{
lean_object* v___x_2175_; lean_object* v___x_2177_; 
v___x_2175_ = lean_unsigned_to_nat(3u);
if (v_isShared_2174_ == 0)
{
lean_ctor_set(v___x_2173_, 4, v_l_2140_);
lean_ctor_set(v___x_2173_, 2, v_v_2047_);
lean_ctor_set(v___x_2173_, 1, v_k_2046_);
lean_ctor_set(v___x_2173_, 0, v___x_2056_);
v___x_2177_ = v___x_2173_;
goto v_reusejp_2176_;
}
else
{
lean_object* v_reuseFailAlloc_2181_; 
v_reuseFailAlloc_2181_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2181_, 0, v___x_2056_);
lean_ctor_set(v_reuseFailAlloc_2181_, 1, v_k_2046_);
lean_ctor_set(v_reuseFailAlloc_2181_, 2, v_v_2047_);
lean_ctor_set(v_reuseFailAlloc_2181_, 3, v_l_2140_);
lean_ctor_set(v_reuseFailAlloc_2181_, 4, v_l_2140_);
v___x_2177_ = v_reuseFailAlloc_2181_;
goto v_reusejp_2176_;
}
v_reusejp_2176_:
{
lean_object* v___x_2179_; 
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 4, v_r_2169_);
lean_ctor_set(v___x_2051_, 3, v___x_2177_);
lean_ctor_set(v___x_2051_, 2, v_v_2171_);
lean_ctor_set(v___x_2051_, 1, v_k_2170_);
lean_ctor_set(v___x_2051_, 0, v___x_2175_);
v___x_2179_ = v___x_2051_;
goto v_reusejp_2178_;
}
else
{
lean_object* v_reuseFailAlloc_2180_; 
v_reuseFailAlloc_2180_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2180_, 0, v___x_2175_);
lean_ctor_set(v_reuseFailAlloc_2180_, 1, v_k_2170_);
lean_ctor_set(v_reuseFailAlloc_2180_, 2, v_v_2171_);
lean_ctor_set(v_reuseFailAlloc_2180_, 3, v___x_2177_);
lean_ctor_set(v_reuseFailAlloc_2180_, 4, v_r_2169_);
v___x_2179_ = v_reuseFailAlloc_2180_;
goto v_reusejp_2178_;
}
v_reusejp_2178_:
{
return v___x_2179_;
}
}
}
}
else
{
lean_object* v___x_2186_; lean_object* v___x_2188_; 
v___x_2186_ = lean_unsigned_to_nat(2u);
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 4, v_impl_2055_);
lean_ctor_set(v___x_2051_, 3, v_r_2169_);
lean_ctor_set(v___x_2051_, 0, v___x_2186_);
v___x_2188_ = v___x_2051_;
goto v_reusejp_2187_;
}
else
{
lean_object* v_reuseFailAlloc_2189_; 
v_reuseFailAlloc_2189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2189_, 0, v___x_2186_);
lean_ctor_set(v_reuseFailAlloc_2189_, 1, v_k_2046_);
lean_ctor_set(v_reuseFailAlloc_2189_, 2, v_v_2047_);
lean_ctor_set(v_reuseFailAlloc_2189_, 3, v_r_2169_);
lean_ctor_set(v_reuseFailAlloc_2189_, 4, v_impl_2055_);
v___x_2188_ = v_reuseFailAlloc_2189_;
goto v_reusejp_2187_;
}
v_reusejp_2187_:
{
return v___x_2188_;
}
}
}
}
}
else
{
lean_object* v___x_2191_; 
lean_dec(v_v_2047_);
lean_dec(v_k_2046_);
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 2, v_v_2043_);
lean_ctor_set(v___x_2051_, 1, v_k_2042_);
v___x_2191_ = v___x_2051_;
goto v_reusejp_2190_;
}
else
{
lean_object* v_reuseFailAlloc_2192_; 
v_reuseFailAlloc_2192_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2192_, 0, v_size_2045_);
lean_ctor_set(v_reuseFailAlloc_2192_, 1, v_k_2042_);
lean_ctor_set(v_reuseFailAlloc_2192_, 2, v_v_2043_);
lean_ctor_set(v_reuseFailAlloc_2192_, 3, v_l_2048_);
lean_ctor_set(v_reuseFailAlloc_2192_, 4, v_r_2049_);
v___x_2191_ = v_reuseFailAlloc_2192_;
goto v_reusejp_2190_;
}
v_reusejp_2190_:
{
return v___x_2191_;
}
}
}
else
{
lean_object* v_impl_2193_; lean_object* v___x_2194_; 
lean_dec(v_size_2045_);
v_impl_2193_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_k_2042_, v_v_2043_, v_l_2048_);
v___x_2194_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_2049_))
{
lean_object* v_size_2195_; lean_object* v_size_2196_; lean_object* v_k_2197_; lean_object* v_v_2198_; lean_object* v_l_2199_; lean_object* v_r_2200_; lean_object* v___x_2201_; lean_object* v___x_2202_; uint8_t v___x_2203_; 
v_size_2195_ = lean_ctor_get(v_r_2049_, 0);
v_size_2196_ = lean_ctor_get(v_impl_2193_, 0);
v_k_2197_ = lean_ctor_get(v_impl_2193_, 1);
v_v_2198_ = lean_ctor_get(v_impl_2193_, 2);
v_l_2199_ = lean_ctor_get(v_impl_2193_, 3);
v_r_2200_ = lean_ctor_get(v_impl_2193_, 4);
lean_inc(v_r_2200_);
v___x_2201_ = lean_unsigned_to_nat(3u);
v___x_2202_ = lean_nat_mul(v___x_2201_, v_size_2195_);
v___x_2203_ = lean_nat_dec_lt(v___x_2202_, v_size_2196_);
lean_dec(v___x_2202_);
if (v___x_2203_ == 0)
{
lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___x_2207_; 
lean_dec(v_r_2200_);
v___x_2204_ = lean_nat_add(v___x_2194_, v_size_2196_);
v___x_2205_ = lean_nat_add(v___x_2204_, v_size_2195_);
lean_dec(v___x_2204_);
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 3, v_impl_2193_);
lean_ctor_set(v___x_2051_, 0, v___x_2205_);
v___x_2207_ = v___x_2051_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2208_; 
v_reuseFailAlloc_2208_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2208_, 0, v___x_2205_);
lean_ctor_set(v_reuseFailAlloc_2208_, 1, v_k_2046_);
lean_ctor_set(v_reuseFailAlloc_2208_, 2, v_v_2047_);
lean_ctor_set(v_reuseFailAlloc_2208_, 3, v_impl_2193_);
lean_ctor_set(v_reuseFailAlloc_2208_, 4, v_r_2049_);
v___x_2207_ = v_reuseFailAlloc_2208_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
return v___x_2207_;
}
}
else
{
lean_object* v___x_2210_; uint8_t v_isShared_2211_; uint8_t v_isSharedCheck_2274_; 
lean_inc(v_l_2199_);
lean_inc(v_v_2198_);
lean_inc(v_k_2197_);
lean_inc(v_size_2196_);
v_isSharedCheck_2274_ = !lean_is_exclusive(v_impl_2193_);
if (v_isSharedCheck_2274_ == 0)
{
lean_object* v_unused_2275_; lean_object* v_unused_2276_; lean_object* v_unused_2277_; lean_object* v_unused_2278_; lean_object* v_unused_2279_; 
v_unused_2275_ = lean_ctor_get(v_impl_2193_, 4);
lean_dec(v_unused_2275_);
v_unused_2276_ = lean_ctor_get(v_impl_2193_, 3);
lean_dec(v_unused_2276_);
v_unused_2277_ = lean_ctor_get(v_impl_2193_, 2);
lean_dec(v_unused_2277_);
v_unused_2278_ = lean_ctor_get(v_impl_2193_, 1);
lean_dec(v_unused_2278_);
v_unused_2279_ = lean_ctor_get(v_impl_2193_, 0);
lean_dec(v_unused_2279_);
v___x_2210_ = v_impl_2193_;
v_isShared_2211_ = v_isSharedCheck_2274_;
goto v_resetjp_2209_;
}
else
{
lean_dec(v_impl_2193_);
v___x_2210_ = lean_box(0);
v_isShared_2211_ = v_isSharedCheck_2274_;
goto v_resetjp_2209_;
}
v_resetjp_2209_:
{
lean_object* v_size_2212_; lean_object* v_size_2213_; lean_object* v_k_2214_; lean_object* v_v_2215_; lean_object* v_l_2216_; lean_object* v_r_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; uint8_t v___x_2220_; 
v_size_2212_ = lean_ctor_get(v_l_2199_, 0);
v_size_2213_ = lean_ctor_get(v_r_2200_, 0);
v_k_2214_ = lean_ctor_get(v_r_2200_, 1);
v_v_2215_ = lean_ctor_get(v_r_2200_, 2);
v_l_2216_ = lean_ctor_get(v_r_2200_, 3);
v_r_2217_ = lean_ctor_get(v_r_2200_, 4);
v___x_2218_ = lean_unsigned_to_nat(2u);
v___x_2219_ = lean_nat_mul(v___x_2218_, v_size_2212_);
v___x_2220_ = lean_nat_dec_lt(v_size_2213_, v___x_2219_);
lean_dec(v___x_2219_);
if (v___x_2220_ == 0)
{
lean_object* v___x_2222_; uint8_t v_isShared_2223_; uint8_t v_isSharedCheck_2249_; 
lean_inc(v_r_2217_);
lean_inc(v_l_2216_);
lean_inc(v_v_2215_);
lean_inc(v_k_2214_);
v_isSharedCheck_2249_ = !lean_is_exclusive(v_r_2200_);
if (v_isSharedCheck_2249_ == 0)
{
lean_object* v_unused_2250_; lean_object* v_unused_2251_; lean_object* v_unused_2252_; lean_object* v_unused_2253_; lean_object* v_unused_2254_; 
v_unused_2250_ = lean_ctor_get(v_r_2200_, 4);
lean_dec(v_unused_2250_);
v_unused_2251_ = lean_ctor_get(v_r_2200_, 3);
lean_dec(v_unused_2251_);
v_unused_2252_ = lean_ctor_get(v_r_2200_, 2);
lean_dec(v_unused_2252_);
v_unused_2253_ = lean_ctor_get(v_r_2200_, 1);
lean_dec(v_unused_2253_);
v_unused_2254_ = lean_ctor_get(v_r_2200_, 0);
lean_dec(v_unused_2254_);
v___x_2222_ = v_r_2200_;
v_isShared_2223_ = v_isSharedCheck_2249_;
goto v_resetjp_2221_;
}
else
{
lean_dec(v_r_2200_);
v___x_2222_ = lean_box(0);
v_isShared_2223_ = v_isSharedCheck_2249_;
goto v_resetjp_2221_;
}
v_resetjp_2221_:
{
lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___y_2227_; lean_object* v___y_2228_; lean_object* v___y_2229_; lean_object* v___x_2237_; lean_object* v___y_2239_; 
v___x_2224_ = lean_nat_add(v___x_2194_, v_size_2196_);
lean_dec(v_size_2196_);
v___x_2225_ = lean_nat_add(v___x_2224_, v_size_2195_);
lean_dec(v___x_2224_);
v___x_2237_ = lean_nat_add(v___x_2194_, v_size_2212_);
if (!lean_is_scalar(v_l_2216_))
{
lean_object* v_size_2247_; 
v_size_2247_ = lean_ctor_get(v_l_2216_, 0);
lean_inc(v_size_2247_);
v___y_2239_ = v_size_2247_;
goto v___jp_2238_;
}
else
{
lean_object* v___x_2248_; 
v___x_2248_ = lean_unsigned_to_nat(0u);
v___y_2239_ = v___x_2248_;
goto v___jp_2238_;
}
v___jp_2226_:
{
lean_object* v___x_2230_; lean_object* v___x_2232_; 
v___x_2230_ = lean_nat_add(v___y_2228_, v___y_2229_);
lean_dec(v___y_2229_);
lean_dec(v___y_2228_);
if (v_isShared_2223_ == 0)
{
lean_ctor_set(v___x_2222_, 4, v_r_2049_);
lean_ctor_set(v___x_2222_, 3, v_r_2217_);
lean_ctor_set(v___x_2222_, 2, v_v_2047_);
lean_ctor_set(v___x_2222_, 1, v_k_2046_);
lean_ctor_set(v___x_2222_, 0, v___x_2230_);
v___x_2232_ = v___x_2222_;
goto v_reusejp_2231_;
}
else
{
lean_object* v_reuseFailAlloc_2236_; 
v_reuseFailAlloc_2236_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2236_, 0, v___x_2230_);
lean_ctor_set(v_reuseFailAlloc_2236_, 1, v_k_2046_);
lean_ctor_set(v_reuseFailAlloc_2236_, 2, v_v_2047_);
lean_ctor_set(v_reuseFailAlloc_2236_, 3, v_r_2217_);
lean_ctor_set(v_reuseFailAlloc_2236_, 4, v_r_2049_);
v___x_2232_ = v_reuseFailAlloc_2236_;
goto v_reusejp_2231_;
}
v_reusejp_2231_:
{
lean_object* v___x_2234_; 
if (v_isShared_2211_ == 0)
{
lean_ctor_set(v___x_2210_, 4, v___x_2232_);
lean_ctor_set(v___x_2210_, 3, v___y_2227_);
lean_ctor_set(v___x_2210_, 2, v_v_2215_);
lean_ctor_set(v___x_2210_, 1, v_k_2214_);
lean_ctor_set(v___x_2210_, 0, v___x_2225_);
v___x_2234_ = v___x_2210_;
goto v_reusejp_2233_;
}
else
{
lean_object* v_reuseFailAlloc_2235_; 
v_reuseFailAlloc_2235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2235_, 0, v___x_2225_);
lean_ctor_set(v_reuseFailAlloc_2235_, 1, v_k_2214_);
lean_ctor_set(v_reuseFailAlloc_2235_, 2, v_v_2215_);
lean_ctor_set(v_reuseFailAlloc_2235_, 3, v___y_2227_);
lean_ctor_set(v_reuseFailAlloc_2235_, 4, v___x_2232_);
v___x_2234_ = v_reuseFailAlloc_2235_;
goto v_reusejp_2233_;
}
v_reusejp_2233_:
{
return v___x_2234_;
}
}
}
v___jp_2238_:
{
lean_object* v___x_2240_; lean_object* v___x_2242_; 
v___x_2240_ = lean_nat_add(v___x_2237_, v___y_2239_);
lean_dec(v___y_2239_);
lean_dec(v___x_2237_);
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 4, v_l_2216_);
lean_ctor_set(v___x_2051_, 3, v_l_2199_);
lean_ctor_set(v___x_2051_, 2, v_v_2198_);
lean_ctor_set(v___x_2051_, 1, v_k_2197_);
lean_ctor_set(v___x_2051_, 0, v___x_2240_);
v___x_2242_ = v___x_2051_;
goto v_reusejp_2241_;
}
else
{
lean_object* v_reuseFailAlloc_2246_; 
v_reuseFailAlloc_2246_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2246_, 0, v___x_2240_);
lean_ctor_set(v_reuseFailAlloc_2246_, 1, v_k_2197_);
lean_ctor_set(v_reuseFailAlloc_2246_, 2, v_v_2198_);
lean_ctor_set(v_reuseFailAlloc_2246_, 3, v_l_2199_);
lean_ctor_set(v_reuseFailAlloc_2246_, 4, v_l_2216_);
v___x_2242_ = v_reuseFailAlloc_2246_;
goto v_reusejp_2241_;
}
v_reusejp_2241_:
{
lean_object* v___x_2243_; 
v___x_2243_ = lean_nat_add(v___x_2194_, v_size_2195_);
if (!lean_is_scalar(v_r_2217_))
{
lean_object* v_size_2244_; 
v_size_2244_ = lean_ctor_get(v_r_2217_, 0);
lean_inc(v_size_2244_);
v___y_2227_ = v___x_2242_;
v___y_2228_ = v___x_2243_;
v___y_2229_ = v_size_2244_;
goto v___jp_2226_;
}
else
{
lean_object* v___x_2245_; 
v___x_2245_ = lean_unsigned_to_nat(0u);
v___y_2227_ = v___x_2242_;
v___y_2228_ = v___x_2243_;
v___y_2229_ = v___x_2245_;
goto v___jp_2226_;
}
}
}
}
}
else
{
lean_object* v___x_2255_; lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2260_; 
lean_del_object(v___x_2051_);
v___x_2255_ = lean_nat_add(v___x_2194_, v_size_2196_);
lean_dec(v_size_2196_);
v___x_2256_ = lean_nat_add(v___x_2255_, v_size_2195_);
lean_dec(v___x_2255_);
v___x_2257_ = lean_nat_add(v___x_2194_, v_size_2195_);
v___x_2258_ = lean_nat_add(v___x_2257_, v_size_2213_);
lean_dec(v___x_2257_);
lean_inc_ref(v_r_2049_);
if (v_isShared_2211_ == 0)
{
lean_ctor_set(v___x_2210_, 4, v_r_2049_);
lean_ctor_set(v___x_2210_, 3, v_r_2200_);
lean_ctor_set(v___x_2210_, 2, v_v_2047_);
lean_ctor_set(v___x_2210_, 1, v_k_2046_);
lean_ctor_set(v___x_2210_, 0, v___x_2258_);
v___x_2260_ = v___x_2210_;
goto v_reusejp_2259_;
}
else
{
lean_object* v_reuseFailAlloc_2273_; 
v_reuseFailAlloc_2273_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2273_, 0, v___x_2258_);
lean_ctor_set(v_reuseFailAlloc_2273_, 1, v_k_2046_);
lean_ctor_set(v_reuseFailAlloc_2273_, 2, v_v_2047_);
lean_ctor_set(v_reuseFailAlloc_2273_, 3, v_r_2200_);
lean_ctor_set(v_reuseFailAlloc_2273_, 4, v_r_2049_);
v___x_2260_ = v_reuseFailAlloc_2273_;
goto v_reusejp_2259_;
}
v_reusejp_2259_:
{
lean_object* v___x_2262_; uint8_t v_isShared_2263_; uint8_t v_isSharedCheck_2267_; 
v_isSharedCheck_2267_ = !lean_is_exclusive(v_r_2049_);
if (v_isSharedCheck_2267_ == 0)
{
lean_object* v_unused_2268_; lean_object* v_unused_2269_; lean_object* v_unused_2270_; lean_object* v_unused_2271_; lean_object* v_unused_2272_; 
v_unused_2268_ = lean_ctor_get(v_r_2049_, 4);
lean_dec(v_unused_2268_);
v_unused_2269_ = lean_ctor_get(v_r_2049_, 3);
lean_dec(v_unused_2269_);
v_unused_2270_ = lean_ctor_get(v_r_2049_, 2);
lean_dec(v_unused_2270_);
v_unused_2271_ = lean_ctor_get(v_r_2049_, 1);
lean_dec(v_unused_2271_);
v_unused_2272_ = lean_ctor_get(v_r_2049_, 0);
lean_dec(v_unused_2272_);
v___x_2262_ = v_r_2049_;
v_isShared_2263_ = v_isSharedCheck_2267_;
goto v_resetjp_2261_;
}
else
{
lean_dec(v_r_2049_);
v___x_2262_ = lean_box(0);
v_isShared_2263_ = v_isSharedCheck_2267_;
goto v_resetjp_2261_;
}
v_resetjp_2261_:
{
lean_object* v___x_2265_; 
if (v_isShared_2263_ == 0)
{
lean_ctor_set(v___x_2262_, 4, v___x_2260_);
lean_ctor_set(v___x_2262_, 3, v_l_2199_);
lean_ctor_set(v___x_2262_, 2, v_v_2198_);
lean_ctor_set(v___x_2262_, 1, v_k_2197_);
lean_ctor_set(v___x_2262_, 0, v___x_2256_);
v___x_2265_ = v___x_2262_;
goto v_reusejp_2264_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v___x_2256_);
lean_ctor_set(v_reuseFailAlloc_2266_, 1, v_k_2197_);
lean_ctor_set(v_reuseFailAlloc_2266_, 2, v_v_2198_);
lean_ctor_set(v_reuseFailAlloc_2266_, 3, v_l_2199_);
lean_ctor_set(v_reuseFailAlloc_2266_, 4, v___x_2260_);
v___x_2265_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2264_;
}
v_reusejp_2264_:
{
return v___x_2265_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2280_; 
v_l_2280_ = lean_ctor_get(v_impl_2193_, 3);
if (!lean_is_scalar(v_l_2280_))
{
lean_object* v_r_2281_; lean_object* v_k_2282_; lean_object* v_v_2283_; lean_object* v___x_2285_; uint8_t v_isShared_2286_; uint8_t v_isSharedCheck_2294_; 
lean_inc_ref(v_l_2280_);
v_r_2281_ = lean_ctor_get(v_impl_2193_, 4);
v_k_2282_ = lean_ctor_get(v_impl_2193_, 1);
v_v_2283_ = lean_ctor_get(v_impl_2193_, 2);
v_isSharedCheck_2294_ = !lean_is_exclusive(v_impl_2193_);
if (v_isSharedCheck_2294_ == 0)
{
lean_object* v_unused_2295_; lean_object* v_unused_2296_; 
v_unused_2295_ = lean_ctor_get(v_impl_2193_, 3);
lean_dec(v_unused_2295_);
v_unused_2296_ = lean_ctor_get(v_impl_2193_, 0);
lean_dec(v_unused_2296_);
v___x_2285_ = v_impl_2193_;
v_isShared_2286_ = v_isSharedCheck_2294_;
goto v_resetjp_2284_;
}
else
{
lean_inc(v_r_2281_);
lean_inc(v_v_2283_);
lean_inc(v_k_2282_);
lean_dec(v_impl_2193_);
v___x_2285_ = lean_box(0);
v_isShared_2286_ = v_isSharedCheck_2294_;
goto v_resetjp_2284_;
}
v_resetjp_2284_:
{
lean_object* v___x_2287_; lean_object* v___x_2289_; 
v___x_2287_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2281_);
if (v_isShared_2286_ == 0)
{
lean_ctor_set(v___x_2285_, 3, v_r_2281_);
lean_ctor_set(v___x_2285_, 2, v_v_2047_);
lean_ctor_set(v___x_2285_, 1, v_k_2046_);
lean_ctor_set(v___x_2285_, 0, v___x_2194_);
v___x_2289_ = v___x_2285_;
goto v_reusejp_2288_;
}
else
{
lean_object* v_reuseFailAlloc_2293_; 
v_reuseFailAlloc_2293_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2293_, 0, v___x_2194_);
lean_ctor_set(v_reuseFailAlloc_2293_, 1, v_k_2046_);
lean_ctor_set(v_reuseFailAlloc_2293_, 2, v_v_2047_);
lean_ctor_set(v_reuseFailAlloc_2293_, 3, v_r_2281_);
lean_ctor_set(v_reuseFailAlloc_2293_, 4, v_r_2281_);
v___x_2289_ = v_reuseFailAlloc_2293_;
goto v_reusejp_2288_;
}
v_reusejp_2288_:
{
lean_object* v___x_2291_; 
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 4, v___x_2289_);
lean_ctor_set(v___x_2051_, 3, v_l_2280_);
lean_ctor_set(v___x_2051_, 2, v_v_2283_);
lean_ctor_set(v___x_2051_, 1, v_k_2282_);
lean_ctor_set(v___x_2051_, 0, v___x_2287_);
v___x_2291_ = v___x_2051_;
goto v_reusejp_2290_;
}
else
{
lean_object* v_reuseFailAlloc_2292_; 
v_reuseFailAlloc_2292_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2292_, 0, v___x_2287_);
lean_ctor_set(v_reuseFailAlloc_2292_, 1, v_k_2282_);
lean_ctor_set(v_reuseFailAlloc_2292_, 2, v_v_2283_);
lean_ctor_set(v_reuseFailAlloc_2292_, 3, v_l_2280_);
lean_ctor_set(v_reuseFailAlloc_2292_, 4, v___x_2289_);
v___x_2291_ = v_reuseFailAlloc_2292_;
goto v_reusejp_2290_;
}
v_reusejp_2290_:
{
return v___x_2291_;
}
}
}
}
else
{
lean_object* v_r_2297_; 
v_r_2297_ = lean_ctor_get(v_impl_2193_, 4);
lean_inc(v_r_2297_);
if (!lean_is_scalar(v_r_2297_))
{
lean_object* v_k_2298_; lean_object* v_v_2299_; lean_object* v___x_2301_; uint8_t v_isShared_2302_; uint8_t v_isSharedCheck_2322_; 
lean_inc(v_l_2280_);
v_k_2298_ = lean_ctor_get(v_impl_2193_, 1);
v_v_2299_ = lean_ctor_get(v_impl_2193_, 2);
v_isSharedCheck_2322_ = !lean_is_exclusive(v_impl_2193_);
if (v_isSharedCheck_2322_ == 0)
{
lean_object* v_unused_2323_; lean_object* v_unused_2324_; lean_object* v_unused_2325_; 
v_unused_2323_ = lean_ctor_get(v_impl_2193_, 4);
lean_dec(v_unused_2323_);
v_unused_2324_ = lean_ctor_get(v_impl_2193_, 3);
lean_dec(v_unused_2324_);
v_unused_2325_ = lean_ctor_get(v_impl_2193_, 0);
lean_dec(v_unused_2325_);
v___x_2301_ = v_impl_2193_;
v_isShared_2302_ = v_isSharedCheck_2322_;
goto v_resetjp_2300_;
}
else
{
lean_inc(v_v_2299_);
lean_inc(v_k_2298_);
lean_dec(v_impl_2193_);
v___x_2301_ = lean_box(0);
v_isShared_2302_ = v_isSharedCheck_2322_;
goto v_resetjp_2300_;
}
v_resetjp_2300_:
{
lean_object* v_k_2303_; lean_object* v_v_2304_; lean_object* v___x_2306_; uint8_t v_isShared_2307_; uint8_t v_isSharedCheck_2318_; 
v_k_2303_ = lean_ctor_get(v_r_2297_, 1);
v_v_2304_ = lean_ctor_get(v_r_2297_, 2);
v_isSharedCheck_2318_ = !lean_is_exclusive(v_r_2297_);
if (v_isSharedCheck_2318_ == 0)
{
lean_object* v_unused_2319_; lean_object* v_unused_2320_; lean_object* v_unused_2321_; 
v_unused_2319_ = lean_ctor_get(v_r_2297_, 4);
lean_dec(v_unused_2319_);
v_unused_2320_ = lean_ctor_get(v_r_2297_, 3);
lean_dec(v_unused_2320_);
v_unused_2321_ = lean_ctor_get(v_r_2297_, 0);
lean_dec(v_unused_2321_);
v___x_2306_ = v_r_2297_;
v_isShared_2307_ = v_isSharedCheck_2318_;
goto v_resetjp_2305_;
}
else
{
lean_inc(v_v_2304_);
lean_inc(v_k_2303_);
lean_dec(v_r_2297_);
v___x_2306_ = lean_box(0);
v_isShared_2307_ = v_isSharedCheck_2318_;
goto v_resetjp_2305_;
}
v_resetjp_2305_:
{
lean_object* v___x_2308_; lean_object* v___x_2310_; 
v___x_2308_ = lean_unsigned_to_nat(3u);
if (v_isShared_2307_ == 0)
{
lean_ctor_set(v___x_2306_, 4, v_l_2280_);
lean_ctor_set(v___x_2306_, 3, v_l_2280_);
lean_ctor_set(v___x_2306_, 2, v_v_2299_);
lean_ctor_set(v___x_2306_, 1, v_k_2298_);
lean_ctor_set(v___x_2306_, 0, v___x_2194_);
v___x_2310_ = v___x_2306_;
goto v_reusejp_2309_;
}
else
{
lean_object* v_reuseFailAlloc_2317_; 
v_reuseFailAlloc_2317_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2317_, 0, v___x_2194_);
lean_ctor_set(v_reuseFailAlloc_2317_, 1, v_k_2298_);
lean_ctor_set(v_reuseFailAlloc_2317_, 2, v_v_2299_);
lean_ctor_set(v_reuseFailAlloc_2317_, 3, v_l_2280_);
lean_ctor_set(v_reuseFailAlloc_2317_, 4, v_l_2280_);
v___x_2310_ = v_reuseFailAlloc_2317_;
goto v_reusejp_2309_;
}
v_reusejp_2309_:
{
lean_object* v___x_2312_; 
if (v_isShared_2302_ == 0)
{
lean_ctor_set(v___x_2301_, 4, v_l_2280_);
lean_ctor_set(v___x_2301_, 2, v_v_2047_);
lean_ctor_set(v___x_2301_, 1, v_k_2046_);
lean_ctor_set(v___x_2301_, 0, v___x_2194_);
v___x_2312_ = v___x_2301_;
goto v_reusejp_2311_;
}
else
{
lean_object* v_reuseFailAlloc_2316_; 
v_reuseFailAlloc_2316_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2316_, 0, v___x_2194_);
lean_ctor_set(v_reuseFailAlloc_2316_, 1, v_k_2046_);
lean_ctor_set(v_reuseFailAlloc_2316_, 2, v_v_2047_);
lean_ctor_set(v_reuseFailAlloc_2316_, 3, v_l_2280_);
lean_ctor_set(v_reuseFailAlloc_2316_, 4, v_l_2280_);
v___x_2312_ = v_reuseFailAlloc_2316_;
goto v_reusejp_2311_;
}
v_reusejp_2311_:
{
lean_object* v___x_2314_; 
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 4, v___x_2312_);
lean_ctor_set(v___x_2051_, 3, v___x_2310_);
lean_ctor_set(v___x_2051_, 2, v_v_2304_);
lean_ctor_set(v___x_2051_, 1, v_k_2303_);
lean_ctor_set(v___x_2051_, 0, v___x_2308_);
v___x_2314_ = v___x_2051_;
goto v_reusejp_2313_;
}
else
{
lean_object* v_reuseFailAlloc_2315_; 
v_reuseFailAlloc_2315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2315_, 0, v___x_2308_);
lean_ctor_set(v_reuseFailAlloc_2315_, 1, v_k_2303_);
lean_ctor_set(v_reuseFailAlloc_2315_, 2, v_v_2304_);
lean_ctor_set(v_reuseFailAlloc_2315_, 3, v___x_2310_);
lean_ctor_set(v_reuseFailAlloc_2315_, 4, v___x_2312_);
v___x_2314_ = v_reuseFailAlloc_2315_;
goto v_reusejp_2313_;
}
v_reusejp_2313_:
{
return v___x_2314_;
}
}
}
}
}
}
else
{
lean_object* v___x_2326_; lean_object* v___x_2328_; 
v___x_2326_ = lean_unsigned_to_nat(2u);
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 4, v_r_2297_);
lean_ctor_set(v___x_2051_, 3, v_impl_2193_);
lean_ctor_set(v___x_2051_, 0, v___x_2326_);
v___x_2328_ = v___x_2051_;
goto v_reusejp_2327_;
}
else
{
lean_object* v_reuseFailAlloc_2329_; 
v_reuseFailAlloc_2329_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2329_, 0, v___x_2326_);
lean_ctor_set(v_reuseFailAlloc_2329_, 1, v_k_2046_);
lean_ctor_set(v_reuseFailAlloc_2329_, 2, v_v_2047_);
lean_ctor_set(v_reuseFailAlloc_2329_, 3, v_impl_2193_);
lean_ctor_set(v_reuseFailAlloc_2329_, 4, v_r_2297_);
v___x_2328_ = v_reuseFailAlloc_2329_;
goto v_reusejp_2327_;
}
v_reusejp_2327_:
{
return v___x_2328_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2331_; lean_object* v___x_2332_; 
v___x_2331_ = lean_unsigned_to_nat(1u);
v___x_2332_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2332_, 0, v___x_2331_);
lean_ctor_set(v___x_2332_, 1, v_k_2042_);
lean_ctor_set(v___x_2332_, 2, v_v_2043_);
lean_ctor_set(v___x_2332_, 3, v_t_2044_);
lean_ctor_set(v___x_2332_, 4, v_t_2044_);
return v___x_2332_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2(lean_object* v_y_2333_, lean_object* v_x_2334_, size_t v_x_2335_, size_t v_x_2336_){
_start:
{
if (lean_ptr_tag(v_x_2334_) == 0)
{
lean_object* v_cs_2337_; size_t v_j_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; uint8_t v___x_2341_; 
v_cs_2337_ = lean_ctor_get(v_x_2334_, 0);
v_j_2338_ = lean_usize_shift_right(v_x_2335_, v_x_2336_);
v___x_2339_ = lean_usize_to_nat(v_j_2338_);
v___x_2340_ = lean_array_get_size(v_cs_2337_);
v___x_2341_ = lean_nat_dec_lt(v___x_2339_, v___x_2340_);
if (v___x_2341_ == 0)
{
lean_dec(v___x_2339_);
lean_dec(v_y_2333_);
return v_x_2334_;
}
else
{
lean_object* v___x_2343_; uint8_t v_isShared_2344_; uint8_t v_isSharedCheck_2360_; 
lean_inc_ref(v_cs_2337_);
v_isSharedCheck_2360_ = !lean_is_exclusive(v_x_2334_);
if (v_isSharedCheck_2360_ == 0)
{
lean_object* v_unused_2361_; 
v_unused_2361_ = lean_ctor_get(v_x_2334_, 0);
lean_dec(v_unused_2361_);
v___x_2343_ = v_x_2334_;
v_isShared_2344_ = v_isSharedCheck_2360_;
goto v_resetjp_2342_;
}
else
{
lean_dec(v_x_2334_);
v___x_2343_ = lean_box(0);
v_isShared_2344_ = v_isSharedCheck_2360_;
goto v_resetjp_2342_;
}
v_resetjp_2342_:
{
size_t v___x_2345_; size_t v___x_2346_; size_t v___x_2347_; size_t v_i_2348_; size_t v___x_2349_; size_t v_shift_2350_; lean_object* v_xs_2351_; lean_object* v_v_2352_; lean_object* v___x_2353_; lean_object* v_xs_x27_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2358_; 
v___x_2345_ = ((size_t)1ULL);
v___x_2346_ = lean_usize_shift_left(v___x_2345_, v_x_2336_);
v___x_2347_ = lean_usize_sub(v___x_2346_, v___x_2345_);
v_i_2348_ = lean_usize_land(v_x_2335_, v___x_2347_);
v___x_2349_ = ((size_t)5ULL);
v_shift_2350_ = lean_usize_sub(v_x_2336_, v___x_2349_);
v_xs_2351_ = lean_ensure_exclusive_array(v_cs_2337_);
v_v_2352_ = lean_array_fget_borrowed(v_xs_2351_, v___x_2339_);
v___x_2353_ = lean_box(0);
v_xs_x27_2354_ = lean_array_fset_exclusive_no_dec(v_xs_2351_, v___x_2339_, v___x_2353_);
v___x_2355_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2(v_y_2333_, v_v_2352_, v_i_2348_, v_shift_2350_);
v___x_2356_ = lean_array_fset(v_xs_x27_2354_, v___x_2339_, v___x_2355_);
lean_dec(v___x_2339_);
if (v_isShared_2344_ == 0)
{
lean_ctor_set(v___x_2343_, 0, v___x_2356_);
v___x_2358_ = v___x_2343_;
goto v_reusejp_2357_;
}
else
{
lean_object* v_reuseFailAlloc_2359_; 
v_reuseFailAlloc_2359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2359_, 0, v___x_2356_);
v___x_2358_ = v_reuseFailAlloc_2359_;
goto v_reusejp_2357_;
}
v_reusejp_2357_:
{
return v___x_2358_;
}
}
}
}
else
{
lean_object* v_vs_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; uint8_t v___x_2365_; 
v_vs_2362_ = lean_ctor_get(v_x_2334_, 0);
v___x_2363_ = lean_usize_to_nat(v_x_2335_);
v___x_2364_ = lean_array_get_size(v_vs_2362_);
v___x_2365_ = lean_nat_dec_lt(v___x_2363_, v___x_2364_);
if (v___x_2365_ == 0)
{
lean_dec(v___x_2363_);
lean_dec(v_y_2333_);
return v_x_2334_;
}
else
{
lean_object* v___x_2367_; uint8_t v_isShared_2368_; uint8_t v_isSharedCheck_2381_; 
lean_inc_ref(v_vs_2362_);
v_isSharedCheck_2381_ = !lean_is_exclusive(v_x_2334_);
if (v_isSharedCheck_2381_ == 0)
{
lean_object* v_unused_2382_; 
v_unused_2382_ = lean_ctor_get(v_x_2334_, 0);
lean_dec(v_unused_2382_);
v___x_2367_ = v_x_2334_;
v_isShared_2368_ = v_isSharedCheck_2381_;
goto v_resetjp_2366_;
}
else
{
lean_dec(v_x_2334_);
v___x_2367_ = lean_box(0);
v_isShared_2368_ = v_isSharedCheck_2381_;
goto v_resetjp_2366_;
}
v_resetjp_2366_:
{
lean_object* v_xs_2369_; lean_object* v_v_2370_; lean_object* v___x_2371_; lean_object* v_xs_x27_2372_; lean_object* v___y_2374_; uint8_t v___x_2379_; 
v_xs_2369_ = lean_ensure_exclusive_array(v_vs_2362_);
v_v_2370_ = lean_array_fget_borrowed(v_xs_2369_, v___x_2363_);
v___x_2371_ = lean_box(0);
v_xs_x27_2372_ = lean_array_fset_exclusive_no_dec(v_xs_2369_, v___x_2363_, v___x_2371_);
v___x_2379_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_y_2333_, v_v_2370_);
if (v___x_2379_ == 0)
{
lean_object* v___x_2380_; 
v___x_2380_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_y_2333_, v___x_2371_, v_v_2370_);
v___y_2374_ = v___x_2380_;
goto v___jp_2373_;
}
else
{
lean_dec(v_y_2333_);
v___y_2374_ = v_v_2370_;
goto v___jp_2373_;
}
v___jp_2373_:
{
lean_object* v___x_2375_; lean_object* v___x_2377_; 
v___x_2375_ = lean_array_fset(v_xs_x27_2372_, v___x_2363_, v___y_2374_);
lean_dec(v___x_2363_);
if (v_isShared_2368_ == 0)
{
lean_ctor_set(v___x_2367_, 0, v___x_2375_);
v___x_2377_ = v___x_2367_;
goto v_reusejp_2376_;
}
else
{
lean_object* v_reuseFailAlloc_2378_; 
v_reuseFailAlloc_2378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2378_, 0, v___x_2375_);
v___x_2377_ = v_reuseFailAlloc_2378_;
goto v_reusejp_2376_;
}
v_reusejp_2376_:
{
return v___x_2377_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2___boxed(lean_object* v_y_2383_, lean_object* v_x_2384_, lean_object* v_x_2385_, lean_object* v_x_2386_){
_start:
{
size_t v_x_4870__boxed_2387_; size_t v_x_4871__boxed_2388_; lean_object* v_res_2389_; 
v_x_4870__boxed_2387_ = lean_unbox_usize(v_x_2385_);
lean_dec(v_x_2385_);
v_x_4871__boxed_2388_ = lean_unbox_usize(v_x_2386_);
lean_dec(v_x_2386_);
v_res_2389_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2(v_y_2383_, v_x_2384_, v_x_4870__boxed_2387_, v_x_4871__boxed_2388_);
return v_res_2389_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2(lean_object* v_y_2390_, lean_object* v_t_2391_, lean_object* v_i_2392_){
_start:
{
lean_object* v_root_2393_; lean_object* v_tail_2394_; lean_object* v_size_2395_; size_t v_shift_2396_; lean_object* v_tailOff_2397_; lean_object* v___x_2399_; uint8_t v_isShared_2400_; uint8_t v_isSharedCheck_2425_; 
v_root_2393_ = lean_ctor_get(v_t_2391_, 0);
v_tail_2394_ = lean_ctor_get(v_t_2391_, 1);
v_size_2395_ = lean_ctor_get(v_t_2391_, 2);
v_shift_2396_ = lean_ctor_get_usize(v_t_2391_, 4);
v_tailOff_2397_ = lean_ctor_get(v_t_2391_, 3);
v_isSharedCheck_2425_ = !lean_is_exclusive(v_t_2391_);
if (v_isSharedCheck_2425_ == 0)
{
v___x_2399_ = v_t_2391_;
v_isShared_2400_ = v_isSharedCheck_2425_;
goto v_resetjp_2398_;
}
else
{
lean_inc(v_tailOff_2397_);
lean_inc(v_size_2395_);
lean_inc(v_tail_2394_);
lean_inc(v_root_2393_);
lean_dec(v_t_2391_);
v___x_2399_ = lean_box(0);
v_isShared_2400_ = v_isSharedCheck_2425_;
goto v_resetjp_2398_;
}
v_resetjp_2398_:
{
uint8_t v___x_2401_; 
v___x_2401_ = lean_nat_dec_le(v_tailOff_2397_, v_i_2392_);
if (v___x_2401_ == 0)
{
size_t v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2405_; 
v___x_2402_ = lean_usize_of_nat(v_i_2392_);
v___x_2403_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2(v_y_2390_, v_root_2393_, v___x_2402_, v_shift_2396_);
if (v_isShared_2400_ == 0)
{
lean_ctor_set(v___x_2399_, 0, v___x_2403_);
v___x_2405_ = v___x_2399_;
goto v_reusejp_2404_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v___x_2403_);
lean_ctor_set(v_reuseFailAlloc_2406_, 1, v_tail_2394_);
lean_ctor_set(v_reuseFailAlloc_2406_, 2, v_size_2395_);
lean_ctor_set(v_reuseFailAlloc_2406_, 3, v_tailOff_2397_);
lean_ctor_set_usize(v_reuseFailAlloc_2406_, 4, v_shift_2396_);
v___x_2405_ = v_reuseFailAlloc_2406_;
goto v_reusejp_2404_;
}
v_reusejp_2404_:
{
return v___x_2405_;
}
}
else
{
lean_object* v___x_2407_; lean_object* v___x_2408_; uint8_t v___x_2409_; 
v___x_2407_ = lean_nat_sub(v_i_2392_, v_tailOff_2397_);
v___x_2408_ = lean_array_get_size(v_tail_2394_);
v___x_2409_ = lean_nat_dec_lt(v___x_2407_, v___x_2408_);
if (v___x_2409_ == 0)
{
lean_object* v___x_2411_; 
lean_dec(v___x_2407_);
lean_dec(v_y_2390_);
if (v_isShared_2400_ == 0)
{
v___x_2411_ = v___x_2399_;
goto v_reusejp_2410_;
}
else
{
lean_object* v_reuseFailAlloc_2412_; 
v_reuseFailAlloc_2412_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2412_, 0, v_root_2393_);
lean_ctor_set(v_reuseFailAlloc_2412_, 1, v_tail_2394_);
lean_ctor_set(v_reuseFailAlloc_2412_, 2, v_size_2395_);
lean_ctor_set(v_reuseFailAlloc_2412_, 3, v_tailOff_2397_);
lean_ctor_set_usize(v_reuseFailAlloc_2412_, 4, v_shift_2396_);
v___x_2411_ = v_reuseFailAlloc_2412_;
goto v_reusejp_2410_;
}
v_reusejp_2410_:
{
return v___x_2411_;
}
}
else
{
lean_object* v_xs_2413_; lean_object* v_v_2414_; lean_object* v___x_2415_; lean_object* v_xs_x27_2416_; lean_object* v___y_2418_; uint8_t v___x_2423_; 
v_xs_2413_ = lean_ensure_exclusive_array(v_tail_2394_);
v_v_2414_ = lean_array_fget_borrowed(v_xs_2413_, v___x_2407_);
v___x_2415_ = lean_box(0);
v_xs_x27_2416_ = lean_array_fset_exclusive_no_dec(v_xs_2413_, v___x_2407_, v___x_2415_);
v___x_2423_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_y_2390_, v_v_2414_);
if (v___x_2423_ == 0)
{
lean_object* v___x_2424_; 
v___x_2424_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_y_2390_, v___x_2415_, v_v_2414_);
v___y_2418_ = v___x_2424_;
goto v___jp_2417_;
}
else
{
lean_dec(v_y_2390_);
v___y_2418_ = v_v_2414_;
goto v___jp_2417_;
}
v___jp_2417_:
{
lean_object* v___x_2419_; lean_object* v___x_2421_; 
v___x_2419_ = lean_array_fset(v_xs_x27_2416_, v___x_2407_, v___y_2418_);
lean_dec(v___x_2407_);
if (v_isShared_2400_ == 0)
{
lean_ctor_set(v___x_2399_, 1, v___x_2419_);
v___x_2421_ = v___x_2399_;
goto v_reusejp_2420_;
}
else
{
lean_object* v_reuseFailAlloc_2422_; 
v_reuseFailAlloc_2422_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2422_, 0, v_root_2393_);
lean_ctor_set(v_reuseFailAlloc_2422_, 1, v___x_2419_);
lean_ctor_set(v_reuseFailAlloc_2422_, 2, v_size_2395_);
lean_ctor_set(v_reuseFailAlloc_2422_, 3, v_tailOff_2397_);
lean_ctor_set_usize(v_reuseFailAlloc_2422_, 4, v_shift_2396_);
v___x_2421_ = v_reuseFailAlloc_2422_;
goto v_reusejp_2420_;
}
v_reusejp_2420_:
{
return v___x_2421_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2___boxed(lean_object* v_y_2426_, lean_object* v_t_2427_, lean_object* v_i_2428_){
_start:
{
lean_object* v_res_2429_; 
v_res_2429_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2(v_y_2426_, v_t_2427_, v_i_2428_);
lean_dec(v_i_2428_);
return v_res_2429_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0(lean_object* v_a_2430_, lean_object* v_y_2431_, lean_object* v_x_2432_, lean_object* v_s_2433_){
_start:
{
lean_object* v_structs_2434_; lean_object* v_typeIdOf_2435_; lean_object* v_exprToStructId_2436_; lean_object* v_exprToStructIdEntries_2437_; lean_object* v_forbiddenNatModules_2438_; lean_object* v_natStructs_2439_; lean_object* v_natTypeIdOf_2440_; lean_object* v_exprToNatStructId_2441_; lean_object* v___x_2442_; uint8_t v___x_2443_; 
v_structs_2434_ = lean_ctor_get(v_s_2433_, 0);
v_typeIdOf_2435_ = lean_ctor_get(v_s_2433_, 1);
v_exprToStructId_2436_ = lean_ctor_get(v_s_2433_, 2);
v_exprToStructIdEntries_2437_ = lean_ctor_get(v_s_2433_, 3);
v_forbiddenNatModules_2438_ = lean_ctor_get(v_s_2433_, 4);
v_natStructs_2439_ = lean_ctor_get(v_s_2433_, 5);
v_natTypeIdOf_2440_ = lean_ctor_get(v_s_2433_, 6);
v_exprToNatStructId_2441_ = lean_ctor_get(v_s_2433_, 7);
v___x_2442_ = lean_array_get_size(v_structs_2434_);
v___x_2443_ = lean_nat_dec_lt(v_a_2430_, v___x_2442_);
if (v___x_2443_ == 0)
{
lean_dec(v_y_2431_);
return v_s_2433_;
}
else
{
lean_object* v___x_2445_; uint8_t v_isShared_2446_; uint8_t v_isSharedCheck_2505_; 
lean_inc_ref(v_exprToNatStructId_2441_);
lean_inc_ref(v_natTypeIdOf_2440_);
lean_inc_ref(v_natStructs_2439_);
lean_inc_ref(v_forbiddenNatModules_2438_);
lean_inc_ref(v_exprToStructIdEntries_2437_);
lean_inc_ref(v_exprToStructId_2436_);
lean_inc_ref(v_typeIdOf_2435_);
lean_inc_ref(v_structs_2434_);
v_isSharedCheck_2505_ = !lean_is_exclusive(v_s_2433_);
if (v_isSharedCheck_2505_ == 0)
{
lean_object* v_unused_2506_; lean_object* v_unused_2507_; lean_object* v_unused_2508_; lean_object* v_unused_2509_; lean_object* v_unused_2510_; lean_object* v_unused_2511_; lean_object* v_unused_2512_; lean_object* v_unused_2513_; 
v_unused_2506_ = lean_ctor_get(v_s_2433_, 7);
lean_dec(v_unused_2506_);
v_unused_2507_ = lean_ctor_get(v_s_2433_, 6);
lean_dec(v_unused_2507_);
v_unused_2508_ = lean_ctor_get(v_s_2433_, 5);
lean_dec(v_unused_2508_);
v_unused_2509_ = lean_ctor_get(v_s_2433_, 4);
lean_dec(v_unused_2509_);
v_unused_2510_ = lean_ctor_get(v_s_2433_, 3);
lean_dec(v_unused_2510_);
v_unused_2511_ = lean_ctor_get(v_s_2433_, 2);
lean_dec(v_unused_2511_);
v_unused_2512_ = lean_ctor_get(v_s_2433_, 1);
lean_dec(v_unused_2512_);
v_unused_2513_ = lean_ctor_get(v_s_2433_, 0);
lean_dec(v_unused_2513_);
v___x_2445_ = v_s_2433_;
v_isShared_2446_ = v_isSharedCheck_2505_;
goto v_resetjp_2444_;
}
else
{
lean_dec(v_s_2433_);
v___x_2445_ = lean_box(0);
v_isShared_2446_ = v_isSharedCheck_2505_;
goto v_resetjp_2444_;
}
v_resetjp_2444_:
{
lean_object* v_v_2447_; lean_object* v_id_2448_; lean_object* v_ringId_x3f_2449_; lean_object* v_type_2450_; lean_object* v_u_2451_; lean_object* v_intModuleInst_2452_; lean_object* v_leInst_x3f_2453_; lean_object* v_ltInst_x3f_2454_; lean_object* v_lawfulOrderLTInst_x3f_2455_; lean_object* v_isPreorderInst_x3f_2456_; lean_object* v_orderedAddInst_x3f_2457_; lean_object* v_isLinearInst_x3f_2458_; lean_object* v_noNatDivInst_x3f_2459_; lean_object* v_ringInst_x3f_2460_; lean_object* v_commRingInst_x3f_2461_; lean_object* v_orderedRingInst_x3f_2462_; lean_object* v_fieldInst_x3f_2463_; lean_object* v_charInst_x3f_2464_; lean_object* v_zero_2465_; lean_object* v_ofNatZero_2466_; lean_object* v_one_x3f_2467_; lean_object* v_leFn_x3f_2468_; lean_object* v_ltFn_x3f_2469_; lean_object* v_addFn_2470_; lean_object* v_zsmulFn_2471_; lean_object* v_nsmulFn_2472_; lean_object* v_zsmulFn_x3f_2473_; lean_object* v_nsmulFn_x3f_2474_; lean_object* v_homomulFn_x3f_2475_; lean_object* v_subFn_2476_; lean_object* v_negFn_2477_; lean_object* v_vars_2478_; lean_object* v_varMap_2479_; lean_object* v_lowers_2480_; lean_object* v_uppers_2481_; lean_object* v_diseqs_2482_; lean_object* v_assignment_2483_; uint8_t v_caseSplits_2484_; lean_object* v_conflict_x3f_2485_; lean_object* v_diseqSplits_2486_; lean_object* v_elimEqs_2487_; lean_object* v_elimStack_2488_; lean_object* v_occurs_2489_; lean_object* v_ignored_2490_; lean_object* v___x_2492_; uint8_t v_isShared_2493_; uint8_t v_isSharedCheck_2504_; 
v_v_2447_ = lean_array_fget(v_structs_2434_, v_a_2430_);
v_id_2448_ = lean_ctor_get(v_v_2447_, 0);
v_ringId_x3f_2449_ = lean_ctor_get(v_v_2447_, 1);
v_type_2450_ = lean_ctor_get(v_v_2447_, 2);
v_u_2451_ = lean_ctor_get(v_v_2447_, 3);
v_intModuleInst_2452_ = lean_ctor_get(v_v_2447_, 4);
v_leInst_x3f_2453_ = lean_ctor_get(v_v_2447_, 5);
v_ltInst_x3f_2454_ = lean_ctor_get(v_v_2447_, 6);
v_lawfulOrderLTInst_x3f_2455_ = lean_ctor_get(v_v_2447_, 7);
v_isPreorderInst_x3f_2456_ = lean_ctor_get(v_v_2447_, 8);
v_orderedAddInst_x3f_2457_ = lean_ctor_get(v_v_2447_, 9);
v_isLinearInst_x3f_2458_ = lean_ctor_get(v_v_2447_, 10);
v_noNatDivInst_x3f_2459_ = lean_ctor_get(v_v_2447_, 11);
v_ringInst_x3f_2460_ = lean_ctor_get(v_v_2447_, 12);
v_commRingInst_x3f_2461_ = lean_ctor_get(v_v_2447_, 13);
v_orderedRingInst_x3f_2462_ = lean_ctor_get(v_v_2447_, 14);
v_fieldInst_x3f_2463_ = lean_ctor_get(v_v_2447_, 15);
v_charInst_x3f_2464_ = lean_ctor_get(v_v_2447_, 16);
v_zero_2465_ = lean_ctor_get(v_v_2447_, 17);
v_ofNatZero_2466_ = lean_ctor_get(v_v_2447_, 18);
v_one_x3f_2467_ = lean_ctor_get(v_v_2447_, 19);
v_leFn_x3f_2468_ = lean_ctor_get(v_v_2447_, 20);
v_ltFn_x3f_2469_ = lean_ctor_get(v_v_2447_, 21);
v_addFn_2470_ = lean_ctor_get(v_v_2447_, 22);
v_zsmulFn_2471_ = lean_ctor_get(v_v_2447_, 23);
v_nsmulFn_2472_ = lean_ctor_get(v_v_2447_, 24);
v_zsmulFn_x3f_2473_ = lean_ctor_get(v_v_2447_, 25);
v_nsmulFn_x3f_2474_ = lean_ctor_get(v_v_2447_, 26);
v_homomulFn_x3f_2475_ = lean_ctor_get(v_v_2447_, 27);
v_subFn_2476_ = lean_ctor_get(v_v_2447_, 28);
v_negFn_2477_ = lean_ctor_get(v_v_2447_, 29);
v_vars_2478_ = lean_ctor_get(v_v_2447_, 30);
v_varMap_2479_ = lean_ctor_get(v_v_2447_, 31);
v_lowers_2480_ = lean_ctor_get(v_v_2447_, 32);
v_uppers_2481_ = lean_ctor_get(v_v_2447_, 33);
v_diseqs_2482_ = lean_ctor_get(v_v_2447_, 34);
v_assignment_2483_ = lean_ctor_get(v_v_2447_, 35);
v_caseSplits_2484_ = lean_ctor_get_uint8(v_v_2447_, sizeof(void*)*42);
v_conflict_x3f_2485_ = lean_ctor_get(v_v_2447_, 36);
v_diseqSplits_2486_ = lean_ctor_get(v_v_2447_, 37);
v_elimEqs_2487_ = lean_ctor_get(v_v_2447_, 38);
v_elimStack_2488_ = lean_ctor_get(v_v_2447_, 39);
v_occurs_2489_ = lean_ctor_get(v_v_2447_, 40);
v_ignored_2490_ = lean_ctor_get(v_v_2447_, 41);
v_isSharedCheck_2504_ = !lean_is_exclusive(v_v_2447_);
if (v_isSharedCheck_2504_ == 0)
{
v___x_2492_ = v_v_2447_;
v_isShared_2493_ = v_isSharedCheck_2504_;
goto v_resetjp_2491_;
}
else
{
lean_inc(v_ignored_2490_);
lean_inc(v_occurs_2489_);
lean_inc(v_elimStack_2488_);
lean_inc(v_elimEqs_2487_);
lean_inc(v_diseqSplits_2486_);
lean_inc(v_conflict_x3f_2485_);
lean_inc(v_assignment_2483_);
lean_inc(v_diseqs_2482_);
lean_inc(v_uppers_2481_);
lean_inc(v_lowers_2480_);
lean_inc(v_varMap_2479_);
lean_inc(v_vars_2478_);
lean_inc(v_negFn_2477_);
lean_inc(v_subFn_2476_);
lean_inc(v_homomulFn_x3f_2475_);
lean_inc(v_nsmulFn_x3f_2474_);
lean_inc(v_zsmulFn_x3f_2473_);
lean_inc(v_nsmulFn_2472_);
lean_inc(v_zsmulFn_2471_);
lean_inc(v_addFn_2470_);
lean_inc(v_ltFn_x3f_2469_);
lean_inc(v_leFn_x3f_2468_);
lean_inc(v_one_x3f_2467_);
lean_inc(v_ofNatZero_2466_);
lean_inc(v_zero_2465_);
lean_inc(v_charInst_x3f_2464_);
lean_inc(v_fieldInst_x3f_2463_);
lean_inc(v_orderedRingInst_x3f_2462_);
lean_inc(v_commRingInst_x3f_2461_);
lean_inc(v_ringInst_x3f_2460_);
lean_inc(v_noNatDivInst_x3f_2459_);
lean_inc(v_isLinearInst_x3f_2458_);
lean_inc(v_orderedAddInst_x3f_2457_);
lean_inc(v_isPreorderInst_x3f_2456_);
lean_inc(v_lawfulOrderLTInst_x3f_2455_);
lean_inc(v_ltInst_x3f_2454_);
lean_inc(v_leInst_x3f_2453_);
lean_inc(v_intModuleInst_2452_);
lean_inc(v_u_2451_);
lean_inc(v_type_2450_);
lean_inc(v_ringId_x3f_2449_);
lean_inc(v_id_2448_);
lean_dec(v_v_2447_);
v___x_2492_ = lean_box(0);
v_isShared_2493_ = v_isSharedCheck_2504_;
goto v_resetjp_2491_;
}
v_resetjp_2491_:
{
lean_object* v___x_2494_; lean_object* v_xs_x27_2495_; lean_object* v___x_2496_; lean_object* v___x_2498_; 
v___x_2494_ = lean_box(0);
v_xs_x27_2495_ = lean_array_fset(v_structs_2434_, v_a_2430_, v___x_2494_);
v___x_2496_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2(v_y_2431_, v_occurs_2489_, v_x_2432_);
if (v_isShared_2493_ == 0)
{
lean_ctor_set(v___x_2492_, 40, v___x_2496_);
v___x_2498_ = v___x_2492_;
goto v_reusejp_2497_;
}
else
{
lean_object* v_reuseFailAlloc_2503_; 
v_reuseFailAlloc_2503_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_2503_, 0, v_id_2448_);
lean_ctor_set(v_reuseFailAlloc_2503_, 1, v_ringId_x3f_2449_);
lean_ctor_set(v_reuseFailAlloc_2503_, 2, v_type_2450_);
lean_ctor_set(v_reuseFailAlloc_2503_, 3, v_u_2451_);
lean_ctor_set(v_reuseFailAlloc_2503_, 4, v_intModuleInst_2452_);
lean_ctor_set(v_reuseFailAlloc_2503_, 5, v_leInst_x3f_2453_);
lean_ctor_set(v_reuseFailAlloc_2503_, 6, v_ltInst_x3f_2454_);
lean_ctor_set(v_reuseFailAlloc_2503_, 7, v_lawfulOrderLTInst_x3f_2455_);
lean_ctor_set(v_reuseFailAlloc_2503_, 8, v_isPreorderInst_x3f_2456_);
lean_ctor_set(v_reuseFailAlloc_2503_, 9, v_orderedAddInst_x3f_2457_);
lean_ctor_set(v_reuseFailAlloc_2503_, 10, v_isLinearInst_x3f_2458_);
lean_ctor_set(v_reuseFailAlloc_2503_, 11, v_noNatDivInst_x3f_2459_);
lean_ctor_set(v_reuseFailAlloc_2503_, 12, v_ringInst_x3f_2460_);
lean_ctor_set(v_reuseFailAlloc_2503_, 13, v_commRingInst_x3f_2461_);
lean_ctor_set(v_reuseFailAlloc_2503_, 14, v_orderedRingInst_x3f_2462_);
lean_ctor_set(v_reuseFailAlloc_2503_, 15, v_fieldInst_x3f_2463_);
lean_ctor_set(v_reuseFailAlloc_2503_, 16, v_charInst_x3f_2464_);
lean_ctor_set(v_reuseFailAlloc_2503_, 17, v_zero_2465_);
lean_ctor_set(v_reuseFailAlloc_2503_, 18, v_ofNatZero_2466_);
lean_ctor_set(v_reuseFailAlloc_2503_, 19, v_one_x3f_2467_);
lean_ctor_set(v_reuseFailAlloc_2503_, 20, v_leFn_x3f_2468_);
lean_ctor_set(v_reuseFailAlloc_2503_, 21, v_ltFn_x3f_2469_);
lean_ctor_set(v_reuseFailAlloc_2503_, 22, v_addFn_2470_);
lean_ctor_set(v_reuseFailAlloc_2503_, 23, v_zsmulFn_2471_);
lean_ctor_set(v_reuseFailAlloc_2503_, 24, v_nsmulFn_2472_);
lean_ctor_set(v_reuseFailAlloc_2503_, 25, v_zsmulFn_x3f_2473_);
lean_ctor_set(v_reuseFailAlloc_2503_, 26, v_nsmulFn_x3f_2474_);
lean_ctor_set(v_reuseFailAlloc_2503_, 27, v_homomulFn_x3f_2475_);
lean_ctor_set(v_reuseFailAlloc_2503_, 28, v_subFn_2476_);
lean_ctor_set(v_reuseFailAlloc_2503_, 29, v_negFn_2477_);
lean_ctor_set(v_reuseFailAlloc_2503_, 30, v_vars_2478_);
lean_ctor_set(v_reuseFailAlloc_2503_, 31, v_varMap_2479_);
lean_ctor_set(v_reuseFailAlloc_2503_, 32, v_lowers_2480_);
lean_ctor_set(v_reuseFailAlloc_2503_, 33, v_uppers_2481_);
lean_ctor_set(v_reuseFailAlloc_2503_, 34, v_diseqs_2482_);
lean_ctor_set(v_reuseFailAlloc_2503_, 35, v_assignment_2483_);
lean_ctor_set(v_reuseFailAlloc_2503_, 36, v_conflict_x3f_2485_);
lean_ctor_set(v_reuseFailAlloc_2503_, 37, v_diseqSplits_2486_);
lean_ctor_set(v_reuseFailAlloc_2503_, 38, v_elimEqs_2487_);
lean_ctor_set(v_reuseFailAlloc_2503_, 39, v_elimStack_2488_);
lean_ctor_set(v_reuseFailAlloc_2503_, 40, v___x_2496_);
lean_ctor_set(v_reuseFailAlloc_2503_, 41, v_ignored_2490_);
lean_ctor_set_uint8(v_reuseFailAlloc_2503_, sizeof(void*)*42, v_caseSplits_2484_);
v___x_2498_ = v_reuseFailAlloc_2503_;
goto v_reusejp_2497_;
}
v_reusejp_2497_:
{
lean_object* v___x_2499_; lean_object* v___x_2501_; 
v___x_2499_ = lean_array_fset(v_xs_x27_2495_, v_a_2430_, v___x_2498_);
if (v_isShared_2446_ == 0)
{
lean_ctor_set(v___x_2445_, 0, v___x_2499_);
v___x_2501_ = v___x_2445_;
goto v_reusejp_2500_;
}
else
{
lean_object* v_reuseFailAlloc_2502_; 
v_reuseFailAlloc_2502_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2502_, 0, v___x_2499_);
lean_ctor_set(v_reuseFailAlloc_2502_, 1, v_typeIdOf_2435_);
lean_ctor_set(v_reuseFailAlloc_2502_, 2, v_exprToStructId_2436_);
lean_ctor_set(v_reuseFailAlloc_2502_, 3, v_exprToStructIdEntries_2437_);
lean_ctor_set(v_reuseFailAlloc_2502_, 4, v_forbiddenNatModules_2438_);
lean_ctor_set(v_reuseFailAlloc_2502_, 5, v_natStructs_2439_);
lean_ctor_set(v_reuseFailAlloc_2502_, 6, v_natTypeIdOf_2440_);
lean_ctor_set(v_reuseFailAlloc_2502_, 7, v_exprToNatStructId_2441_);
v___x_2501_ = v_reuseFailAlloc_2502_;
goto v_reusejp_2500_;
}
v_reusejp_2500_:
{
return v___x_2501_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0___boxed(lean_object* v_a_2514_, lean_object* v_y_2515_, lean_object* v_x_2516_, lean_object* v_s_2517_){
_start:
{
lean_object* v_res_2518_; 
v_res_2518_ = l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0(v_a_2514_, v_y_2515_, v_x_2516_, v_s_2517_);
lean_dec(v_x_2516_);
lean_dec(v_a_2514_);
return v_res_2518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc(lean_object* v_x_2519_, lean_object* v_y_2520_, lean_object* v_a_2521_, lean_object* v_a_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_, lean_object* v_a_2525_, lean_object* v_a_2526_, lean_object* v_a_2527_, lean_object* v_a_2528_, lean_object* v_a_2529_, lean_object* v_a_2530_, lean_object* v_a_2531_){
_start:
{
lean_object* v___f_2533_; lean_object* v___x_2534_; 
lean_inc(v_x_2519_);
lean_inc(v_y_2520_);
lean_inc(v_a_2521_);
v___f_2533_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2533_, 0, v_a_2521_);
lean_closure_set(v___f_2533_, 1, v_y_2520_);
lean_closure_set(v___f_2533_, 2, v_x_2519_);
v___x_2534_ = l_Lean_Meta_Grind_Arith_Linear_getOccursOf(v_x_2519_, v_a_2521_, v_a_2522_, v_a_2523_, v_a_2524_, v_a_2525_, v_a_2526_, v_a_2527_, v_a_2528_, v_a_2529_, v_a_2530_, v_a_2531_);
lean_dec(v_x_2519_);
if (lean_ptr_tag(v___x_2534_) == 0)
{
lean_object* v_a_2535_; lean_object* v___x_2537_; uint8_t v_isShared_2538_; uint8_t v_isSharedCheck_2546_; 
v_a_2535_ = lean_ctor_get(v___x_2534_, 0);
v_isSharedCheck_2546_ = !lean_is_exclusive(v___x_2534_);
if (v_isSharedCheck_2546_ == 0)
{
v___x_2537_ = v___x_2534_;
v_isShared_2538_ = v_isSharedCheck_2546_;
goto v_resetjp_2536_;
}
else
{
lean_inc(v_a_2535_);
lean_dec(v___x_2534_);
v___x_2537_ = lean_box(0);
v_isShared_2538_ = v_isSharedCheck_2546_;
goto v_resetjp_2536_;
}
v_resetjp_2536_:
{
uint8_t v___x_2539_; 
v___x_2539_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_y_2520_, v_a_2535_);
lean_dec(v_a_2535_);
lean_dec(v_y_2520_);
if (v___x_2539_ == 0)
{
lean_object* v___x_2540_; lean_object* v___x_2541_; 
lean_del_object(v___x_2537_);
v___x_2540_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_2541_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2540_, v___f_2533_, v_a_2522_);
return v___x_2541_;
}
else
{
lean_object* v___x_2542_; lean_object* v___x_2544_; 
lean_dec_ref(v___f_2533_);
v___x_2542_ = lean_box(0);
if (v_isShared_2538_ == 0)
{
lean_ctor_set(v___x_2537_, 0, v___x_2542_);
v___x_2544_ = v___x_2537_;
goto v_reusejp_2543_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v___x_2542_);
v___x_2544_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2543_;
}
v_reusejp_2543_:
{
return v___x_2544_;
}
}
}
}
else
{
lean_object* v_a_2547_; lean_object* v___x_2549_; uint8_t v_isShared_2550_; uint8_t v_isSharedCheck_2554_; 
lean_dec_ref(v___f_2533_);
lean_dec(v_y_2520_);
v_a_2547_ = lean_ctor_get(v___x_2534_, 0);
v_isSharedCheck_2554_ = !lean_is_exclusive(v___x_2534_);
if (v_isSharedCheck_2554_ == 0)
{
v___x_2549_ = v___x_2534_;
v_isShared_2550_ = v_isSharedCheck_2554_;
goto v_resetjp_2548_;
}
else
{
lean_inc(v_a_2547_);
lean_dec(v___x_2534_);
v___x_2549_ = lean_box(0);
v_isShared_2550_ = v_isSharedCheck_2554_;
goto v_resetjp_2548_;
}
v_resetjp_2548_:
{
lean_object* v___x_2552_; 
if (v_isShared_2550_ == 0)
{
v___x_2552_ = v___x_2549_;
goto v_reusejp_2551_;
}
else
{
lean_object* v_reuseFailAlloc_2553_; 
v_reuseFailAlloc_2553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2553_, 0, v_a_2547_);
v___x_2552_ = v_reuseFailAlloc_2553_;
goto v_reusejp_2551_;
}
v_reusejp_2551_:
{
return v___x_2552_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___boxed(lean_object* v_x_2555_, lean_object* v_y_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_, lean_object* v_a_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_){
_start:
{
lean_object* v_res_2569_; 
v_res_2569_ = l_Lean_Meta_Grind_Arith_Linear_addOcc(v_x_2555_, v_y_2556_, v_a_2557_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_, v_a_2562_, v_a_2563_, v_a_2564_, v_a_2565_, v_a_2566_, v_a_2567_);
lean_dec(v_a_2567_);
lean_dec_ref(v_a_2566_);
lean_dec(v_a_2565_);
lean_dec_ref(v_a_2564_);
lean_dec(v_a_2563_);
lean_dec_ref(v_a_2562_);
lean_dec(v_a_2561_);
lean_dec_ref(v_a_2560_);
lean_dec(v_a_2559_);
lean_dec(v_a_2558_);
lean_dec(v_a_2557_);
return v_res_2569_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0(lean_object* v_00_u03b2_2570_, lean_object* v_k_2571_, lean_object* v_t_2572_){
_start:
{
uint8_t v___x_2573_; 
v___x_2573_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_k_2571_, v_t_2572_);
return v___x_2573_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___boxed(lean_object* v_00_u03b2_2574_, lean_object* v_k_2575_, lean_object* v_t_2576_){
_start:
{
uint8_t v_res_2577_; lean_object* v_r_2578_; 
v_res_2577_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0(v_00_u03b2_2574_, v_k_2575_, v_t_2576_);
lean_dec(v_t_2576_);
lean_dec(v_k_2575_);
v_r_2578_ = lean_box(v_res_2577_);
return v_r_2578_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1(lean_object* v_00_u03b2_2579_, lean_object* v_k_2580_, lean_object* v_v_2581_, lean_object* v_t_2582_, lean_object* v_hl_2583_){
_start:
{
lean_object* v___x_2584_; 
v___x_2584_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_k_2580_, v_v_2581_, v_t_2582_);
return v___x_2584_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go(lean_object* v_y_2585_, lean_object* v_p_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_, lean_object* v_a_2591_, lean_object* v_a_2592_, lean_object* v_a_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_, lean_object* v_a_2596_, lean_object* v_a_2597_){
_start:
{
if (lean_obj_tag(v_p_2586_) == 1)
{
lean_object* v_v_2599_; lean_object* v_p_2600_; lean_object* v___x_2601_; 
v_v_2599_ = lean_ctor_get(v_p_2586_, 1);
lean_inc(v_v_2599_);
v_p_2600_ = lean_ctor_get(v_p_2586_, 2);
lean_inc(v_p_2600_);
lean_dec_ref_known(v_p_2586_, 3);
lean_inc(v_y_2585_);
v___x_2601_ = l_Lean_Meta_Grind_Arith_Linear_addOcc(v_v_2599_, v_y_2585_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_, v_a_2594_, v_a_2595_, v_a_2596_, v_a_2597_);
if (lean_ptr_tag(v___x_2601_) == 0)
{
lean_dec_ref_known(v___x_2601_, 1);
v_p_2586_ = v_p_2600_;
goto _start;
}
else
{
lean_dec(v_p_2600_);
lean_dec(v_y_2585_);
return v___x_2601_;
}
}
else
{
lean_object* v___x_2603_; lean_object* v___x_2604_; 
lean_dec(v_p_2586_);
lean_dec(v_y_2585_);
v___x_2603_ = lean_box(0);
v___x_2604_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2604_, 0, v___x_2603_);
return v___x_2604_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go___boxed(lean_object* v_y_2605_, lean_object* v_p_2606_, lean_object* v_a_2607_, lean_object* v_a_2608_, lean_object* v_a_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_, lean_object* v_a_2612_, lean_object* v_a_2613_, lean_object* v_a_2614_, lean_object* v_a_2615_, lean_object* v_a_2616_, lean_object* v_a_2617_, lean_object* v_a_2618_){
_start:
{
lean_object* v_res_2619_; 
v_res_2619_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go(v_y_2605_, v_p_2606_, v_a_2607_, v_a_2608_, v_a_2609_, v_a_2610_, v_a_2611_, v_a_2612_, v_a_2613_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_);
lean_dec(v_a_2617_);
lean_dec_ref(v_a_2616_);
lean_dec(v_a_2615_);
lean_dec_ref(v_a_2614_);
lean_dec(v_a_2613_);
lean_dec_ref(v_a_2612_);
lean_dec(v_a_2611_);
lean_dec_ref(v_a_2610_);
lean_dec(v_a_2609_);
lean_dec(v_a_2608_);
lean_dec(v_a_2607_);
return v_res_2619_;
}
}
static lean_object* _init_l_Lean_Grind_Linarith_Poly_updateOccs___closed__1(void){
_start:
{
lean_object* v___x_2621_; lean_object* v___x_2622_; 
v___x_2621_ = ((lean_object*)(l_Lean_Grind_Linarith_Poly_updateOccs___closed__0));
v___x_2622_ = l_Lean_stringToMessageData(v___x_2621_);
return v___x_2622_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_updateOccs(lean_object* v_p_2623_, lean_object* v_a_2624_, lean_object* v_a_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_, lean_object* v_a_2629_, lean_object* v_a_2630_, lean_object* v_a_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_, lean_object* v_a_2634_){
_start:
{
if (lean_obj_tag(v_p_2623_) == 1)
{
lean_object* v_v_2636_; lean_object* v_p_2637_; lean_object* v___x_2638_; 
v_v_2636_ = lean_ctor_get(v_p_2623_, 1);
lean_inc(v_v_2636_);
v_p_2637_ = lean_ctor_get(v_p_2623_, 2);
lean_inc(v_p_2637_);
lean_dec_ref_known(v_p_2623_, 3);
v___x_2638_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go(v_v_2636_, v_p_2637_, v_a_2624_, v_a_2625_, v_a_2626_, v_a_2627_, v_a_2628_, v_a_2629_, v_a_2630_, v_a_2631_, v_a_2632_, v_a_2633_, v_a_2634_);
return v___x_2638_;
}
else
{
lean_object* v___x_2639_; lean_object* v___x_2640_; 
lean_dec(v_p_2623_);
v___x_2639_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_updateOccs___closed__1, &l_Lean_Grind_Linarith_Poly_updateOccs___closed__1_once, _init_l_Lean_Grind_Linarith_Poly_updateOccs___closed__1);
v___x_2640_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_2639_, v_a_2631_, v_a_2632_, v_a_2633_, v_a_2634_);
return v___x_2640_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_updateOccs___boxed(lean_object* v_p_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_, lean_object* v_a_2646_, lean_object* v_a_2647_, lean_object* v_a_2648_, lean_object* v_a_2649_, lean_object* v_a_2650_, lean_object* v_a_2651_, lean_object* v_a_2652_, lean_object* v_a_2653_){
_start:
{
lean_object* v_res_2654_; 
v_res_2654_ = l_Lean_Grind_Linarith_Poly_updateOccs(v_p_2641_, v_a_2642_, v_a_2643_, v_a_2644_, v_a_2645_, v_a_2646_, v_a_2647_, v_a_2648_, v_a_2649_, v_a_2650_, v_a_2651_, v_a_2652_);
lean_dec(v_a_2652_);
lean_dec_ref(v_a_2651_);
lean_dec(v_a_2650_);
lean_dec_ref(v_a_2649_);
lean_dec(v_a_2648_);
lean_dec_ref(v_a_2647_);
lean_dec(v_a_2646_);
lean_dec_ref(v_a_2645_);
lean_dec(v_a_2644_);
lean_dec(v_a_2643_);
lean_dec(v_a_2642_);
return v_res_2654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_findVarToSubst(lean_object* v_p_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_, lean_object* v_a_2660_, lean_object* v_a_2661_, lean_object* v_a_2662_, lean_object* v_a_2663_, lean_object* v_a_2664_, lean_object* v_a_2665_, lean_object* v_a_2666_){
_start:
{
if (!lean_is_scalar(v_p_2655_))
{
lean_object* v_k_2670_; lean_object* v_v_2671_; lean_object* v_p_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; 
v_k_2670_ = lean_ctor_get(v_p_2655_, 0);
v_v_2671_ = lean_ctor_get(v_p_2655_, 1);
v_p_2672_ = lean_ctor_get(v_p_2655_, 2);
v___x_2673_ = lean_box(0);
v___x_2674_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_2656_, v_a_2657_, v_a_2658_, v_a_2659_, v_a_2660_, v_a_2661_, v_a_2662_, v_a_2663_, v_a_2664_, v_a_2665_, v_a_2666_);
if (lean_ptr_tag(v___x_2674_) == 0)
{
lean_object* v_a_2675_; lean_object* v___x_2677_; uint8_t v_isShared_2678_; uint8_t v_isSharedCheck_2700_; 
v_a_2675_ = lean_ctor_get(v___x_2674_, 0);
v_isSharedCheck_2700_ = !lean_is_exclusive(v___x_2674_);
if (v_isSharedCheck_2700_ == 0)
{
v___x_2677_ = v___x_2674_;
v_isShared_2678_ = v_isSharedCheck_2700_;
goto v_resetjp_2676_;
}
else
{
lean_inc(v_a_2675_);
lean_dec(v___x_2674_);
v___x_2677_ = lean_box(0);
v_isShared_2678_ = v_isSharedCheck_2700_;
goto v_resetjp_2676_;
}
v_resetjp_2676_:
{
lean_object* v___y_2680_; lean_object* v_elimEqs_2695_; lean_object* v_size_2696_; uint8_t v___x_2697_; 
v_elimEqs_2695_ = lean_ctor_get(v_a_2675_, 38);
lean_inc_ref(v_elimEqs_2695_);
lean_dec(v_a_2675_);
v_size_2696_ = lean_ctor_get(v_elimEqs_2695_, 2);
v___x_2697_ = lean_nat_dec_lt(v_v_2671_, v_size_2696_);
if (v___x_2697_ == 0)
{
lean_object* v___x_2698_; 
lean_dec_ref(v_elimEqs_2695_);
v___x_2698_ = l_outOfBounds___redArg(v___x_2673_);
v___y_2680_ = v___x_2698_;
goto v___jp_2679_;
}
else
{
lean_object* v___x_2699_; 
v___x_2699_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2673_, v_elimEqs_2695_, v_v_2671_);
lean_dec_ref(v_elimEqs_2695_);
v___y_2680_ = v___x_2699_;
goto v___jp_2679_;
}
v___jp_2679_:
{
if (lean_obj_tag(v___y_2680_) == 1)
{
lean_object* v_val_2681_; lean_object* v___x_2683_; uint8_t v_isShared_2684_; uint8_t v_isSharedCheck_2693_; 
v_val_2681_ = lean_ctor_get(v___y_2680_, 0);
v_isSharedCheck_2693_ = !lean_is_exclusive(v___y_2680_);
if (v_isSharedCheck_2693_ == 0)
{
v___x_2683_ = v___y_2680_;
v_isShared_2684_ = v_isSharedCheck_2693_;
goto v_resetjp_2682_;
}
else
{
lean_inc(v_val_2681_);
lean_dec(v___y_2680_);
v___x_2683_ = lean_box(0);
v_isShared_2684_ = v_isSharedCheck_2693_;
goto v_resetjp_2682_;
}
v_resetjp_2682_:
{
lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2688_; 
lean_inc(v_v_2671_);
v___x_2685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2685_, 0, v_v_2671_);
lean_ctor_set(v___x_2685_, 1, v_val_2681_);
lean_inc(v_k_2670_);
v___x_2686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2686_, 0, v_k_2670_);
lean_ctor_set(v___x_2686_, 1, v___x_2685_);
if (v_isShared_2684_ == 0)
{
lean_ctor_set(v___x_2683_, 0, v___x_2686_);
v___x_2688_ = v___x_2683_;
goto v_reusejp_2687_;
}
else
{
lean_object* v_reuseFailAlloc_2692_; 
v_reuseFailAlloc_2692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2692_, 0, v___x_2686_);
v___x_2688_ = v_reuseFailAlloc_2692_;
goto v_reusejp_2687_;
}
v_reusejp_2687_:
{
lean_object* v___x_2690_; 
if (v_isShared_2678_ == 0)
{
lean_ctor_set(v___x_2677_, 0, v___x_2688_);
v___x_2690_ = v___x_2677_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2691_; 
v_reuseFailAlloc_2691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2691_, 0, v___x_2688_);
v___x_2690_ = v_reuseFailAlloc_2691_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
return v___x_2690_;
}
}
}
}
else
{
lean_dec(v___y_2680_);
lean_del_object(v___x_2677_);
v_p_2655_ = v_p_2672_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_2701_; lean_object* v___x_2703_; uint8_t v_isShared_2704_; uint8_t v_isSharedCheck_2708_; 
v_a_2701_ = lean_ctor_get(v___x_2674_, 0);
v_isSharedCheck_2708_ = !lean_is_exclusive(v___x_2674_);
if (v_isSharedCheck_2708_ == 0)
{
v___x_2703_ = v___x_2674_;
v_isShared_2704_ = v_isSharedCheck_2708_;
goto v_resetjp_2702_;
}
else
{
lean_inc(v_a_2701_);
lean_dec(v___x_2674_);
v___x_2703_ = lean_box(0);
v_isShared_2704_ = v_isSharedCheck_2708_;
goto v_resetjp_2702_;
}
v_resetjp_2702_:
{
lean_object* v___x_2706_; 
if (v_isShared_2704_ == 0)
{
v___x_2706_ = v___x_2703_;
goto v_reusejp_2705_;
}
else
{
lean_object* v_reuseFailAlloc_2707_; 
v_reuseFailAlloc_2707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2707_, 0, v_a_2701_);
v___x_2706_ = v_reuseFailAlloc_2707_;
goto v_reusejp_2705_;
}
v_reusejp_2705_:
{
return v___x_2706_;
}
}
}
}
else
{
lean_object* v___x_2668_; lean_object* v___x_2669_; 
v___x_2668_ = lean_box(0);
v___x_2669_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2669_, 0, v___x_2668_);
return v___x_2669_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_findVarToSubst___boxed(lean_object* v_p_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_, lean_object* v_a_2715_, lean_object* v_a_2716_, lean_object* v_a_2717_, lean_object* v_a_2718_, lean_object* v_a_2719_, lean_object* v_a_2720_, lean_object* v_a_2721_){
_start:
{
lean_object* v_res_2722_; 
v_res_2722_ = l_Lean_Grind_Linarith_Poly_findVarToSubst(v_p_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_, v_a_2714_, v_a_2715_, v_a_2716_, v_a_2717_, v_a_2718_, v_a_2719_, v_a_2720_);
lean_dec(v_a_2720_);
lean_dec_ref(v_a_2719_);
lean_dec(v_a_2718_);
lean_dec_ref(v_a_2717_);
lean_dec(v_a_2716_);
lean_dec_ref(v_a_2715_);
lean_dec(v_a_2714_);
lean_dec_ref(v_a_2713_);
lean_dec(v_a_2712_);
lean_dec(v_a_2711_);
lean_dec(v_a_2710_);
lean_dec(v_p_2709_);
return v_res_2722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffsAux(lean_object* v_x_2723_, lean_object* v_x_2724_){
_start:
{
if (!lean_is_scalar(v_x_2723_))
{
lean_object* v_k_2725_; lean_object* v_p_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; 
v_k_2725_ = lean_ctor_get(v_x_2723_, 0);
v_p_2726_ = lean_ctor_get(v_x_2723_, 2);
v___x_2727_ = lean_nat_to_int(v_x_2724_);
v___x_2728_ = l_Int_gcd(v_k_2725_, v___x_2727_);
lean_dec(v___x_2727_);
v_x_2723_ = v_p_2726_;
v_x_2724_ = v___x_2728_;
goto _start;
}
else
{
return v_x_2724_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffsAux___boxed(lean_object* v_x_2730_, lean_object* v_x_2731_){
_start:
{
lean_object* v_res_2732_; 
v_res_2732_ = l_Lean_Grind_Linarith_Poly_gcdCoeffsAux(v_x_2730_, v_x_2731_);
lean_dec(v_x_2730_);
return v_res_2732_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffs(lean_object* v_p_2733_){
_start:
{
if (!lean_is_scalar(v_p_2733_))
{
lean_object* v_k_2735_; lean_object* v_p_2736_; lean_object* v___x_2737_; lean_object* v___x_2738_; 
v_k_2735_ = lean_ctor_get(v_p_2733_, 0);
v_p_2736_ = lean_ctor_get(v_p_2733_, 2);
v___x_2737_ = lean_nat_abs(v_k_2735_);
v___x_2738_ = l_Lean_Grind_Linarith_Poly_gcdCoeffsAux(v_p_2736_, v___x_2737_);
return v___x_2738_;
}
else
{
lean_object* v___x_2734_; 
v___x_2734_ = lean_unsigned_to_nat(1u);
return v___x_2734_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffs___boxed(lean_object* v_p_2739_){
_start:
{
lean_object* v_res_2740_; 
v_res_2740_ = l_Lean_Grind_Linarith_Poly_gcdCoeffs(v_p_2739_);
lean_dec(v_p_2739_);
return v_res_2740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_div(lean_object* v_p_2741_, lean_object* v_k_2742_){
_start:
{
if (!lean_is_scalar(v_p_2741_))
{
lean_object* v_k_2743_; lean_object* v_v_2744_; lean_object* v_p_2745_; lean_object* v___x_2747_; uint8_t v_isShared_2748_; uint8_t v_isSharedCheck_2754_; 
v_k_2743_ = lean_ctor_get(v_p_2741_, 0);
v_v_2744_ = lean_ctor_get(v_p_2741_, 1);
v_p_2745_ = lean_ctor_get(v_p_2741_, 2);
v_isSharedCheck_2754_ = !lean_is_exclusive(v_p_2741_);
if (v_isSharedCheck_2754_ == 0)
{
v___x_2747_ = v_p_2741_;
v_isShared_2748_ = v_isSharedCheck_2754_;
goto v_resetjp_2746_;
}
else
{
lean_inc(v_p_2745_);
lean_inc(v_v_2744_);
lean_inc(v_k_2743_);
lean_dec(v_p_2741_);
v___x_2747_ = lean_box(0);
v_isShared_2748_ = v_isSharedCheck_2754_;
goto v_resetjp_2746_;
}
v_resetjp_2746_:
{
lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2752_; 
v___x_2749_ = lean_int_ediv(v_k_2743_, v_k_2742_);
lean_dec(v_k_2743_);
v___x_2750_ = l_Lean_Grind_Linarith_Poly_div(v_p_2745_, v_k_2742_);
if (v_isShared_2748_ == 0)
{
lean_ctor_set(v___x_2747_, 2, v___x_2750_);
lean_ctor_set(v___x_2747_, 0, v___x_2749_);
v___x_2752_ = v___x_2747_;
goto v_reusejp_2751_;
}
else
{
lean_object* v_reuseFailAlloc_2753_; 
v_reuseFailAlloc_2753_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2753_, 0, v___x_2749_);
lean_ctor_set(v_reuseFailAlloc_2753_, 1, v_v_2744_);
lean_ctor_set(v_reuseFailAlloc_2753_, 2, v___x_2750_);
v___x_2752_ = v_reuseFailAlloc_2753_;
goto v_reusejp_2751_;
}
v_reusejp_2751_:
{
return v___x_2752_;
}
}
}
else
{
return v_p_2741_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_div___boxed(lean_object* v_p_2755_, lean_object* v_k_2756_){
_start:
{
lean_object* v_res_2757_; 
v_res_2757_ = l_Lean_Grind_Linarith_Poly_div(v_p_2755_, v_k_2756_);
lean_dec(v_k_2756_);
return v_res_2757_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0(void){
_start:
{
lean_object* v___x_2758_; lean_object* v___x_2759_; 
v___x_2758_ = lean_unsigned_to_nat(1u);
v___x_2759_ = lean_nat_to_int(v___x_2758_);
return v___x_2759_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1(void){
_start:
{
lean_object* v___x_2760_; lean_object* v___x_2761_; 
v___x_2760_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0);
v___x_2761_ = lean_int_neg(v___x_2760_);
return v___x_2761_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go(lean_object* v_k_2762_, lean_object* v_x_2763_, lean_object* v_p_2764_){
_start:
{
lean_object* v___x_2765_; uint8_t v___x_2766_; 
v___x_2765_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0);
v___x_2766_ = lean_int_dec_eq(v_k_2762_, v___x_2765_);
if (v___x_2766_ == 0)
{
lean_object* v___x_2767_; uint8_t v___x_2768_; 
v___x_2767_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1);
v___x_2768_ = lean_int_dec_eq(v_k_2762_, v___x_2767_);
if (v___x_2768_ == 0)
{
if (!lean_is_scalar(v_p_2764_))
{
lean_object* v_k_2770_; lean_object* v_v_2771_; lean_object* v_p_2772_; lean_object* v___x_2773_; lean_object* v___x_2774_; uint8_t v___x_2775_; 
v_k_2770_ = lean_ctor_get(v_p_2764_, 0);
lean_inc(v_k_2770_);
v_v_2771_ = lean_ctor_get(v_p_2764_, 1);
lean_inc(v_v_2771_);
v_p_2772_ = lean_ctor_get(v_p_2764_, 2);
lean_inc(v_p_2772_);
lean_dec_ref_known(v_p_2764_, 3);
v___x_2773_ = lean_nat_abs(v_k_2770_);
v___x_2774_ = lean_nat_abs(v_k_2762_);
v___x_2775_ = lean_nat_dec_lt(v___x_2773_, v___x_2774_);
lean_dec(v___x_2774_);
lean_dec(v___x_2773_);
if (v___x_2775_ == 0)
{
lean_dec(v_v_2771_);
lean_dec(v_k_2770_);
v_p_2764_ = v_p_2772_;
goto _start;
}
else
{
lean_dec(v_x_2763_);
lean_dec(v_k_2762_);
v_k_2762_ = v_k_2770_;
v_x_2763_ = v_v_2771_;
v_p_2764_ = v_p_2772_;
goto _start;
}
}
else
{
lean_object* v___x_2769_; 
v___x_2769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2769_, 0, v_k_2762_);
lean_ctor_set(v___x_2769_, 1, v_x_2763_);
return v___x_2769_;
}
}
else
{
lean_object* v___x_2778_; 
lean_dec(v_p_2764_);
v___x_2778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2778_, 0, v_k_2762_);
lean_ctor_set(v___x_2778_, 1, v_x_2763_);
return v___x_2778_;
}
}
else
{
lean_object* v___x_2779_; 
lean_dec(v_p_2764_);
v___x_2779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2779_, 0, v_k_2762_);
lean_ctor_set(v___x_2779_, 1, v_x_2763_);
return v___x_2779_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_pickVarToElim_x3f(lean_object* v_p_2780_){
_start:
{
if (!lean_is_scalar(v_p_2780_))
{
lean_object* v_k_2782_; lean_object* v_v_2783_; lean_object* v_p_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; 
v_k_2782_ = lean_ctor_get(v_p_2780_, 0);
lean_inc(v_k_2782_);
v_v_2783_ = lean_ctor_get(v_p_2780_, 1);
lean_inc(v_v_2783_);
v_p_2784_ = lean_ctor_get(v_p_2780_, 2);
lean_inc(v_p_2784_);
lean_dec_ref_known(v_p_2780_, 3);
v___x_2785_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go(v_k_2782_, v_v_2783_, v_p_2784_);
v___x_2786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2786_, 0, v___x_2785_);
return v___x_2786_;
}
else
{
lean_object* v___x_2781_; 
v___x_2781_ = lean_box(0);
return v___x_2781_;
}
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Gcd(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Util(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Gcd(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(builtin);
}
#ifdef __cplusplus
}
#endif
