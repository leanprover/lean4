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
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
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
size_t lean_usize_add(size_t, size_t);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_348_, lean_object* v_vals_349_, lean_object* v_i_350_, lean_object* v_k_351_){
_start:
{
lean_object* v___x_352_; uint8_t v___x_353_; 
v___x_352_ = lean_array_get_size(v_keys_348_);
v___x_353_ = lean_nat_dec_lt(v_i_350_, v___x_352_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; 
lean_dec(v_i_350_);
v___x_354_ = lean_box(0);
return v___x_354_;
}
else
{
lean_object* v_k_x27_355_; size_t v___x_356_; size_t v___x_357_; uint8_t v___x_358_; 
v_k_x27_355_ = lean_array_fget_borrowed(v_keys_348_, v_i_350_);
v___x_356_ = lean_ptr_addr(v_k_351_);
v___x_357_ = lean_ptr_addr(v_k_x27_355_);
v___x_358_ = lean_usize_dec_eq(v___x_356_, v___x_357_);
if (v___x_358_ == 0)
{
lean_object* v___x_359_; lean_object* v___x_360_; 
v___x_359_ = lean_unsigned_to_nat(1u);
v___x_360_ = lean_nat_add(v_i_350_, v___x_359_);
lean_dec(v_i_350_);
v_i_350_ = v___x_360_;
goto _start;
}
else
{
lean_object* v___x_362_; lean_object* v___x_363_; 
v___x_362_ = lean_array_fget_borrowed(v_vals_349_, v_i_350_);
lean_dec(v_i_350_);
lean_inc(v___x_362_);
v___x_363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_363_, 0, v___x_362_);
return v___x_363_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_364_, lean_object* v_vals_365_, lean_object* v_i_366_, lean_object* v_k_367_){
_start:
{
lean_object* v_res_368_; 
v_res_368_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_364_, v_vals_365_, v_i_366_, v_k_367_);
lean_dec_ref(v_k_367_);
lean_dec_ref(v_vals_365_);
lean_dec_ref(v_keys_364_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg(lean_object* v_x_369_, size_t v_x_370_, lean_object* v_x_371_){
_start:
{
if (lean_ptr_tag(v_x_369_) == 0)
{
lean_object* v_es_372_; lean_object* v___x_373_; size_t v___x_374_; size_t v___x_375_; lean_object* v_j_376_; lean_object* v___x_377_; 
v_es_372_ = lean_ctor_get(v_x_369_, 0);
v___x_373_ = lean_box(2);
v___x_374_ = ((size_t)31ULL);
v___x_375_ = lean_usize_land(v_x_370_, v___x_374_);
v_j_376_ = lean_usize_to_nat(v___x_375_);
v___x_377_ = lean_array_get_borrowed(v___x_373_, v_es_372_, v_j_376_);
lean_dec(v_j_376_);
switch(lean_obj_tag(v___x_377_))
{
case 0:
{
lean_object* v_key_378_; lean_object* v_val_379_; size_t v___x_380_; size_t v___x_381_; uint8_t v___x_382_; 
v_key_378_ = lean_ctor_get(v___x_377_, 0);
v_val_379_ = lean_ctor_get(v___x_377_, 1);
v___x_380_ = lean_ptr_addr(v_x_371_);
v___x_381_ = lean_ptr_addr(v_key_378_);
v___x_382_ = lean_usize_dec_eq(v___x_380_, v___x_381_);
if (v___x_382_ == 0)
{
lean_object* v___x_383_; 
v___x_383_ = lean_box(0);
return v___x_383_;
}
else
{
lean_object* v___x_384_; 
lean_inc(v_val_379_);
v___x_384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_384_, 0, v_val_379_);
return v___x_384_;
}
}
case 1:
{
lean_object* v_node_385_; size_t v___x_386_; size_t v___x_387_; 
v_node_385_ = lean_ctor_get(v___x_377_, 0);
v___x_386_ = ((size_t)5ULL);
v___x_387_ = lean_usize_shift_right(v_x_370_, v___x_386_);
v_x_369_ = v_node_385_;
v_x_370_ = v___x_387_;
goto _start;
}
default: 
{
lean_object* v___x_389_; 
v___x_389_ = lean_box(0);
return v___x_389_;
}
}
}
else
{
lean_object* v_ks_390_; lean_object* v_vs_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v_ks_390_ = lean_ctor_get(v_x_369_, 0);
v_vs_391_ = lean_ctor_get(v_x_369_, 1);
v___x_392_ = lean_unsigned_to_nat(0u);
v___x_393_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(v_ks_390_, v_vs_391_, v___x_392_, v_x_371_);
return v___x_393_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_394_, lean_object* v_x_395_, lean_object* v_x_396_){
_start:
{
size_t v_x_653__boxed_397_; lean_object* v_res_398_; 
v_x_653__boxed_397_ = lean_unbox_usize(v_x_395_);
lean_dec(v_x_395_);
v_res_398_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg(v_x_394_, v_x_653__boxed_397_, v_x_396_);
lean_dec_ref(v_x_396_);
lean_dec_ref(v_x_394_);
return v_res_398_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg(lean_object* v_x_399_, lean_object* v_x_400_){
_start:
{
size_t v___x_401_; size_t v___x_402_; size_t v___x_403_; uint64_t v___x_404_; size_t v___x_405_; lean_object* v___x_406_; 
v___x_401_ = lean_ptr_addr(v_x_400_);
v___x_402_ = ((size_t)3ULL);
v___x_403_ = lean_usize_shift_right(v___x_401_, v___x_402_);
v___x_404_ = lean_usize_to_uint64(v___x_403_);
v___x_405_ = lean_uint64_to_usize(v___x_404_);
v___x_406_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg(v_x_399_, v___x_405_, v_x_400_);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg___boxed(lean_object* v_x_407_, lean_object* v_x_408_){
_start:
{
lean_object* v_res_409_; 
v_res_409_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg(v_x_407_, v_x_408_);
lean_dec_ref(v_x_408_);
lean_dec_ref(v_x_407_);
return v_res_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(lean_object* v_e_410_, lean_object* v_a_411_, lean_object* v_a_412_){
_start:
{
lean_object* v___x_414_; 
v___x_414_ = l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(v_a_411_, v_a_412_);
if (lean_ptr_tag(v___x_414_) == 0)
{
lean_object* v_a_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_424_; 
v_a_415_ = lean_ctor_get(v___x_414_, 0);
v_isSharedCheck_424_ = !lean_is_exclusive(v___x_414_);
if (v_isSharedCheck_424_ == 0)
{
v___x_417_ = v___x_414_;
v_isShared_418_ = v_isSharedCheck_424_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_a_415_);
lean_dec(v___x_414_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_424_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
lean_object* v_exprToStructId_419_; lean_object* v___x_420_; lean_object* v___x_422_; 
v_exprToStructId_419_ = lean_ctor_get(v_a_415_, 2);
lean_inc_ref(v_exprToStructId_419_);
lean_dec(v_a_415_);
v___x_420_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg(v_exprToStructId_419_, v_e_410_);
lean_dec_ref(v_exprToStructId_419_);
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 0, v___x_420_);
v___x_422_ = v___x_417_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v___x_420_);
v___x_422_ = v_reuseFailAlloc_423_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
return v___x_422_;
}
}
}
else
{
lean_object* v_a_425_; lean_object* v___x_427_; uint8_t v_isShared_428_; uint8_t v_isSharedCheck_432_; 
v_a_425_ = lean_ctor_get(v___x_414_, 0);
v_isSharedCheck_432_ = !lean_is_exclusive(v___x_414_);
if (v_isSharedCheck_432_ == 0)
{
v___x_427_ = v___x_414_;
v_isShared_428_ = v_isSharedCheck_432_;
goto v_resetjp_426_;
}
else
{
lean_inc(v_a_425_);
lean_dec(v___x_414_);
v___x_427_ = lean_box(0);
v_isShared_428_ = v_isSharedCheck_432_;
goto v_resetjp_426_;
}
v_resetjp_426_:
{
lean_object* v___x_430_; 
if (v_isShared_428_ == 0)
{
v___x_430_ = v___x_427_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_431_; 
v_reuseFailAlloc_431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_431_, 0, v_a_425_);
v___x_430_ = v_reuseFailAlloc_431_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
return v___x_430_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg___boxed(lean_object* v_e_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_){
_start:
{
lean_object* v_res_437_; 
v_res_437_ = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_e_433_, v_a_434_, v_a_435_);
lean_dec_ref(v_a_435_);
lean_dec(v_a_434_);
lean_dec_ref(v_e_433_);
return v_res_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f(lean_object* v_e_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_){
_start:
{
lean_object* v___x_450_; 
v___x_450_ = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_e_438_, v_a_439_, v_a_447_);
return v___x_450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___boxed(lean_object* v_e_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_){
_start:
{
lean_object* v_res_463_; 
v_res_463_ = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f(v_e_451_, v_a_452_, v_a_453_, v_a_454_, v_a_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_);
lean_dec(v_a_461_);
lean_dec_ref(v_a_460_);
lean_dec(v_a_459_);
lean_dec_ref(v_a_458_);
lean_dec(v_a_457_);
lean_dec_ref(v_a_456_);
lean_dec(v_a_455_);
lean_dec_ref(v_a_454_);
lean_dec(v_a_453_);
lean_dec(v_a_452_);
lean_dec_ref(v_e_451_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0(lean_object* v_00_u03b2_464_, lean_object* v_x_465_, lean_object* v_x_466_){
_start:
{
lean_object* v___x_467_; 
v___x_467_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg(v_x_465_, v_x_466_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___boxed(lean_object* v_00_u03b2_468_, lean_object* v_x_469_, lean_object* v_x_470_){
_start:
{
lean_object* v_res_471_; 
v_res_471_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0(v_00_u03b2_468_, v_x_469_, v_x_470_);
lean_dec_ref(v_x_470_);
lean_dec_ref(v_x_469_);
return v_res_471_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0(lean_object* v_00_u03b2_472_, lean_object* v_x_473_, size_t v_x_474_, lean_object* v_x_475_){
_start:
{
lean_object* v___x_476_; 
v___x_476_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg(v_x_473_, v_x_474_, v_x_475_);
return v___x_476_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_477_, lean_object* v_x_478_, lean_object* v_x_479_, lean_object* v_x_480_){
_start:
{
size_t v_x_774__boxed_481_; lean_object* v_res_482_; 
v_x_774__boxed_481_ = lean_unbox_usize(v_x_479_);
lean_dec(v_x_479_);
v_res_482_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0(v_00_u03b2_477_, v_x_478_, v_x_774__boxed_481_, v_x_480_);
lean_dec_ref(v_x_480_);
lean_dec_ref(v_x_478_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_483_, lean_object* v_keys_484_, lean_object* v_vals_485_, lean_object* v_heq_486_, lean_object* v_i_487_, lean_object* v_k_488_){
_start:
{
lean_object* v___x_489_; 
v___x_489_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_484_, v_vals_485_, v_i_487_, v_k_488_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_490_, lean_object* v_keys_491_, lean_object* v_vals_492_, lean_object* v_heq_493_, lean_object* v_i_494_, lean_object* v_k_495_){
_start:
{
lean_object* v_res_496_; 
v_res_496_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1(v_00_u03b2_490_, v_keys_491_, v_vals_492_, v_heq_493_, v_i_494_, v_k_495_);
lean_dec_ref(v_k_495_);
lean_dec_ref(v_vals_492_);
lean_dec_ref(v_keys_491_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_497_, lean_object* v_x_498_, lean_object* v_x_499_, lean_object* v_x_500_){
_start:
{
lean_object* v_ks_501_; lean_object* v_vs_502_; lean_object* v___x_504_; uint8_t v_isShared_505_; uint8_t v_isSharedCheck_528_; 
v_ks_501_ = lean_ctor_get(v_x_497_, 0);
v_vs_502_ = lean_ctor_get(v_x_497_, 1);
v_isSharedCheck_528_ = !lean_is_exclusive(v_x_497_);
if (v_isSharedCheck_528_ == 0)
{
v___x_504_ = v_x_497_;
v_isShared_505_ = v_isSharedCheck_528_;
goto v_resetjp_503_;
}
else
{
lean_inc(v_vs_502_);
lean_inc(v_ks_501_);
lean_dec(v_x_497_);
v___x_504_ = lean_box(0);
v_isShared_505_ = v_isSharedCheck_528_;
goto v_resetjp_503_;
}
v_resetjp_503_:
{
lean_object* v___x_506_; uint8_t v___x_507_; 
v___x_506_ = lean_array_get_size(v_ks_501_);
v___x_507_ = lean_nat_dec_lt(v_x_498_, v___x_506_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_511_; 
lean_dec(v_x_498_);
v___x_508_ = lean_array_push(v_ks_501_, v_x_499_);
v___x_509_ = lean_array_push(v_vs_502_, v_x_500_);
if (v_isShared_505_ == 0)
{
lean_ctor_set(v___x_504_, 1, v___x_509_);
lean_ctor_set(v___x_504_, 0, v___x_508_);
v___x_511_ = v___x_504_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v___x_508_);
lean_ctor_set(v_reuseFailAlloc_512_, 1, v___x_509_);
v___x_511_ = v_reuseFailAlloc_512_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
return v___x_511_;
}
}
else
{
lean_object* v_k_x27_513_; size_t v___x_514_; size_t v___x_515_; uint8_t v___x_516_; 
v_k_x27_513_ = lean_array_fget_borrowed(v_ks_501_, v_x_498_);
v___x_514_ = lean_ptr_addr(v_x_499_);
v___x_515_ = lean_ptr_addr(v_k_x27_513_);
v___x_516_ = lean_usize_dec_eq(v___x_514_, v___x_515_);
if (v___x_516_ == 0)
{
lean_object* v___x_518_; 
if (v_isShared_505_ == 0)
{
v___x_518_ = v___x_504_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v_ks_501_);
lean_ctor_set(v_reuseFailAlloc_522_, 1, v_vs_502_);
v___x_518_ = v_reuseFailAlloc_522_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_519_ = lean_unsigned_to_nat(1u);
v___x_520_ = lean_nat_add(v_x_498_, v___x_519_);
lean_dec(v_x_498_);
v_x_497_ = v___x_518_;
v_x_498_ = v___x_520_;
goto _start;
}
}
else
{
lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_526_; 
v___x_523_ = lean_array_fset(v_ks_501_, v_x_498_, v_x_499_);
v___x_524_ = lean_array_fset(v_vs_502_, v_x_498_, v_x_500_);
lean_dec(v_x_498_);
if (v_isShared_505_ == 0)
{
lean_ctor_set(v___x_504_, 1, v___x_524_);
lean_ctor_set(v___x_504_, 0, v___x_523_);
v___x_526_ = v___x_504_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v___x_523_);
lean_ctor_set(v_reuseFailAlloc_527_, 1, v___x_524_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1___redArg(lean_object* v_n_529_, lean_object* v_k_530_, lean_object* v_v_531_){
_start:
{
lean_object* v___x_532_; lean_object* v___x_533_; 
v___x_532_ = lean_unsigned_to_nat(0u);
v___x_533_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2___redArg(v_n_529_, v___x_532_, v_k_530_, v_v_531_);
return v___x_533_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_534_; 
v___x_534_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_534_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(lean_object* v_x_535_, size_t v_x_536_, size_t v_x_537_, lean_object* v_x_538_, lean_object* v_x_539_){
_start:
{
if (lean_ptr_tag(v_x_535_) == 0)
{
lean_object* v_es_540_; size_t v___x_541_; size_t v___x_542_; lean_object* v_j_543_; lean_object* v___x_544_; uint8_t v___x_545_; 
v_es_540_ = lean_ctor_get(v_x_535_, 0);
v___x_541_ = ((size_t)31ULL);
v___x_542_ = lean_usize_land(v_x_536_, v___x_541_);
v_j_543_ = lean_usize_to_nat(v___x_542_);
v___x_544_ = lean_array_get_size(v_es_540_);
v___x_545_ = lean_nat_dec_lt(v_j_543_, v___x_544_);
if (v___x_545_ == 0)
{
lean_dec(v_j_543_);
lean_dec(v_x_539_);
lean_dec_ref(v_x_538_);
return v_x_535_;
}
else
{
lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_587_; 
lean_inc_ref(v_es_540_);
v_isSharedCheck_587_ = !lean_is_exclusive(v_x_535_);
if (v_isSharedCheck_587_ == 0)
{
lean_object* v_unused_588_; 
v_unused_588_ = lean_ctor_get(v_x_535_, 0);
lean_dec(v_unused_588_);
v___x_547_ = v_x_535_;
v_isShared_548_ = v_isSharedCheck_587_;
goto v_resetjp_546_;
}
else
{
lean_dec(v_x_535_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_587_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v_xs_549_; lean_object* v_v_550_; lean_object* v___x_551_; lean_object* v_xs_x27_552_; lean_object* v___y_554_; 
v_xs_549_ = lean_ensure_exclusive_array(v_es_540_);
v_v_550_ = lean_array_fget_borrowed(v_xs_549_, v_j_543_);
v___x_551_ = lean_box(0);
v_xs_x27_552_ = lean_array_fset_exclusive_no_dec(v_xs_549_, v_j_543_, v___x_551_);
switch(lean_obj_tag(v_v_550_))
{
case 0:
{
lean_object* v_key_559_; lean_object* v_val_560_; lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_572_; 
v_key_559_ = lean_ctor_get(v_v_550_, 0);
v_val_560_ = lean_ctor_get(v_v_550_, 1);
v_isSharedCheck_572_ = !lean_is_exclusive(v_v_550_);
if (v_isSharedCheck_572_ == 0)
{
v___x_562_ = v_v_550_;
v_isShared_563_ = v_isSharedCheck_572_;
goto v_resetjp_561_;
}
else
{
lean_inc(v_val_560_);
lean_inc(v_key_559_);
lean_dec(v_v_550_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_572_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
size_t v___x_564_; size_t v___x_565_; uint8_t v___x_566_; 
v___x_564_ = lean_ptr_addr(v_x_538_);
v___x_565_ = lean_ptr_addr(v_key_559_);
v___x_566_ = lean_usize_dec_eq(v___x_564_, v___x_565_);
if (v___x_566_ == 0)
{
lean_object* v___x_567_; lean_object* v___x_568_; 
lean_del_object(v___x_562_);
v___x_567_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_559_, v_val_560_, v_x_538_, v_x_539_);
v___x_568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_568_, 0, v___x_567_);
v___y_554_ = v___x_568_;
goto v___jp_553_;
}
else
{
lean_object* v___x_570_; 
lean_dec(v_val_560_);
lean_dec(v_key_559_);
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 1, v_x_539_);
lean_ctor_set(v___x_562_, 0, v_x_538_);
v___x_570_ = v___x_562_;
goto v_reusejp_569_;
}
else
{
lean_object* v_reuseFailAlloc_571_; 
v_reuseFailAlloc_571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_571_, 0, v_x_538_);
lean_ctor_set(v_reuseFailAlloc_571_, 1, v_x_539_);
v___x_570_ = v_reuseFailAlloc_571_;
goto v_reusejp_569_;
}
v_reusejp_569_:
{
v___y_554_ = v___x_570_;
goto v___jp_553_;
}
}
}
}
case 1:
{
lean_object* v_node_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_585_; 
v_node_573_ = lean_ctor_get(v_v_550_, 0);
v_isSharedCheck_585_ = !lean_is_exclusive(v_v_550_);
if (v_isSharedCheck_585_ == 0)
{
v___x_575_ = v_v_550_;
v_isShared_576_ = v_isSharedCheck_585_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_node_573_);
lean_dec(v_v_550_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_585_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
size_t v___x_577_; size_t v___x_578_; size_t v___x_579_; size_t v___x_580_; lean_object* v___x_581_; lean_object* v___x_583_; 
v___x_577_ = ((size_t)5ULL);
v___x_578_ = lean_usize_shift_right(v_x_536_, v___x_577_);
v___x_579_ = ((size_t)1ULL);
v___x_580_ = lean_usize_add(v_x_537_, v___x_579_);
v___x_581_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_node_573_, v___x_578_, v___x_580_, v_x_538_, v_x_539_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 0, v___x_581_);
v___x_583_ = v___x_575_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_584_; 
v_reuseFailAlloc_584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_584_, 0, v___x_581_);
v___x_583_ = v_reuseFailAlloc_584_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
v___y_554_ = v___x_583_;
goto v___jp_553_;
}
}
}
default: 
{
lean_object* v___x_586_; 
v___x_586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_586_, 0, v_x_538_);
lean_ctor_set(v___x_586_, 1, v_x_539_);
v___y_554_ = v___x_586_;
goto v___jp_553_;
}
}
v___jp_553_:
{
lean_object* v___x_555_; lean_object* v___x_557_; 
v___x_555_ = lean_array_fset(v_xs_x27_552_, v_j_543_, v___y_554_);
lean_dec(v_j_543_);
if (v_isShared_548_ == 0)
{
lean_ctor_set(v___x_547_, 0, v___x_555_);
v___x_557_ = v___x_547_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v___x_555_);
v___x_557_ = v_reuseFailAlloc_558_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
return v___x_557_;
}
}
}
}
}
else
{
lean_object* v_ks_589_; lean_object* v_vs_590_; lean_object* v___x_592_; uint8_t v_isShared_593_; uint8_t v_isSharedCheck_608_; 
v_ks_589_ = lean_ctor_get(v_x_535_, 0);
v_vs_590_ = lean_ctor_get(v_x_535_, 1);
v_isSharedCheck_608_ = !lean_is_exclusive(v_x_535_);
if (v_isSharedCheck_608_ == 0)
{
v___x_592_ = v_x_535_;
v_isShared_593_ = v_isSharedCheck_608_;
goto v_resetjp_591_;
}
else
{
lean_inc(v_vs_590_);
lean_inc(v_ks_589_);
lean_dec(v_x_535_);
v___x_592_ = lean_box(0);
v_isShared_593_ = v_isSharedCheck_608_;
goto v_resetjp_591_;
}
v_resetjp_591_:
{
lean_object* v___x_595_; 
if (v_isShared_593_ == 0)
{
v___x_595_ = v___x_592_;
goto v_reusejp_594_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v_ks_589_);
lean_ctor_set(v_reuseFailAlloc_607_, 1, v_vs_590_);
v___x_595_ = v_reuseFailAlloc_607_;
goto v_reusejp_594_;
}
v_reusejp_594_:
{
lean_object* v_newNode_596_; size_t v___x_597_; uint8_t v___x_598_; 
v_newNode_596_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1___redArg(v___x_595_, v_x_538_, v_x_539_);
v___x_597_ = ((size_t)7ULL);
v___x_598_ = lean_usize_dec_le(v___x_597_, v_x_537_);
if (v___x_598_ == 0)
{
lean_object* v___x_599_; lean_object* v___x_600_; uint8_t v___x_601_; 
v___x_599_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_596_);
v___x_600_ = lean_unsigned_to_nat(4u);
v___x_601_ = lean_nat_dec_lt(v___x_599_, v___x_600_);
lean_dec(v___x_599_);
if (v___x_601_ == 0)
{
lean_object* v_ks_602_; lean_object* v_vs_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; 
v_ks_602_ = lean_ctor_get(v_newNode_596_, 0);
lean_inc_ref(v_ks_602_);
v_vs_603_ = lean_ctor_get(v_newNode_596_, 1);
lean_inc_ref(v_vs_603_);
lean_dec_ref(v_newNode_596_);
v___x_604_ = lean_unsigned_to_nat(0u);
v___x_605_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0);
v___x_606_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg(v_x_537_, v_ks_602_, v_vs_603_, v___x_604_, v___x_605_);
lean_dec_ref(v_vs_603_);
lean_dec_ref(v_ks_602_);
return v___x_606_;
}
else
{
return v_newNode_596_;
}
}
else
{
return v_newNode_596_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg(size_t v_depth_609_, lean_object* v_keys_610_, lean_object* v_vals_611_, lean_object* v_i_612_, lean_object* v_entries_613_){
_start:
{
lean_object* v___x_614_; uint8_t v___x_615_; 
v___x_614_ = lean_array_get_size(v_keys_610_);
v___x_615_ = lean_nat_dec_lt(v_i_612_, v___x_614_);
if (v___x_615_ == 0)
{
lean_dec(v_i_612_);
return v_entries_613_;
}
else
{
lean_object* v_k_616_; lean_object* v_v_617_; size_t v___x_618_; size_t v___x_619_; size_t v___x_620_; uint64_t v___x_621_; size_t v_h_622_; size_t v___x_623_; lean_object* v___x_624_; size_t v___x_625_; size_t v___x_626_; size_t v___x_627_; size_t v_h_628_; lean_object* v___x_629_; lean_object* v___x_630_; 
v_k_616_ = lean_array_fget_borrowed(v_keys_610_, v_i_612_);
v_v_617_ = lean_array_fget_borrowed(v_vals_611_, v_i_612_);
v___x_618_ = lean_ptr_addr(v_k_616_);
v___x_619_ = ((size_t)3ULL);
v___x_620_ = lean_usize_shift_right(v___x_618_, v___x_619_);
v___x_621_ = lean_usize_to_uint64(v___x_620_);
v_h_622_ = lean_uint64_to_usize(v___x_621_);
v___x_623_ = ((size_t)5ULL);
v___x_624_ = lean_unsigned_to_nat(1u);
v___x_625_ = ((size_t)1ULL);
v___x_626_ = lean_usize_sub(v_depth_609_, v___x_625_);
v___x_627_ = lean_usize_mul(v___x_623_, v___x_626_);
v_h_628_ = lean_usize_shift_right(v_h_622_, v___x_627_);
v___x_629_ = lean_nat_add(v_i_612_, v___x_624_);
lean_dec(v_i_612_);
lean_inc(v_v_617_);
lean_inc(v_k_616_);
v___x_630_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_entries_613_, v_h_628_, v_depth_609_, v_k_616_, v_v_617_);
v_i_612_ = v___x_629_;
v_entries_613_ = v___x_630_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_632_, lean_object* v_keys_633_, lean_object* v_vals_634_, lean_object* v_i_635_, lean_object* v_entries_636_){
_start:
{
size_t v_depth_boxed_637_; lean_object* v_res_638_; 
v_depth_boxed_637_ = lean_unbox_usize(v_depth_632_);
lean_dec(v_depth_632_);
v_res_638_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg(v_depth_boxed_637_, v_keys_633_, v_vals_634_, v_i_635_, v_entries_636_);
lean_dec_ref(v_vals_634_);
lean_dec_ref(v_keys_633_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___boxed(lean_object* v_x_639_, lean_object* v_x_640_, lean_object* v_x_641_, lean_object* v_x_642_, lean_object* v_x_643_){
_start:
{
size_t v_x_6080__boxed_644_; size_t v_x_6081__boxed_645_; lean_object* v_res_646_; 
v_x_6080__boxed_644_ = lean_unbox_usize(v_x_640_);
lean_dec(v_x_640_);
v_x_6081__boxed_645_ = lean_unbox_usize(v_x_641_);
lean_dec(v_x_641_);
v_res_646_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_x_639_, v_x_6080__boxed_644_, v_x_6081__boxed_645_, v_x_642_, v_x_643_);
return v_res_646_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0___redArg(lean_object* v_x_647_, lean_object* v_x_648_, lean_object* v_x_649_){
_start:
{
size_t v___x_650_; size_t v___x_651_; size_t v___x_652_; uint64_t v___x_653_; size_t v___x_654_; size_t v___x_655_; lean_object* v___x_656_; 
v___x_650_ = lean_ptr_addr(v_x_648_);
v___x_651_ = ((size_t)3ULL);
v___x_652_ = lean_usize_shift_right(v___x_650_, v___x_651_);
v___x_653_ = lean_usize_to_uint64(v___x_652_);
v___x_654_ = lean_uint64_to_usize(v___x_653_);
v___x_655_ = ((size_t)1ULL);
v___x_656_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_x_647_, v___x_654_, v___x_655_, v_x_648_, v_x_649_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0(lean_object* v_e_657_, lean_object* v_a_658_, lean_object* v_s_659_){
_start:
{
lean_object* v_structs_660_; lean_object* v_typeIdOf_661_; lean_object* v_exprToStructId_662_; lean_object* v_exprToStructIdEntries_663_; lean_object* v_forbiddenNatModules_664_; lean_object* v_natStructs_665_; lean_object* v_natTypeIdOf_666_; lean_object* v_exprToNatStructId_667_; lean_object* v___x_669_; uint8_t v_isShared_670_; uint8_t v_isSharedCheck_677_; 
v_structs_660_ = lean_ctor_get(v_s_659_, 0);
v_typeIdOf_661_ = lean_ctor_get(v_s_659_, 1);
v_exprToStructId_662_ = lean_ctor_get(v_s_659_, 2);
v_exprToStructIdEntries_663_ = lean_ctor_get(v_s_659_, 3);
v_forbiddenNatModules_664_ = lean_ctor_get(v_s_659_, 4);
v_natStructs_665_ = lean_ctor_get(v_s_659_, 5);
v_natTypeIdOf_666_ = lean_ctor_get(v_s_659_, 6);
v_exprToNatStructId_667_ = lean_ctor_get(v_s_659_, 7);
v_isSharedCheck_677_ = !lean_is_exclusive(v_s_659_);
if (v_isSharedCheck_677_ == 0)
{
v___x_669_ = v_s_659_;
v_isShared_670_ = v_isSharedCheck_677_;
goto v_resetjp_668_;
}
else
{
lean_inc(v_exprToNatStructId_667_);
lean_inc(v_natTypeIdOf_666_);
lean_inc(v_natStructs_665_);
lean_inc(v_forbiddenNatModules_664_);
lean_inc(v_exprToStructIdEntries_663_);
lean_inc(v_exprToStructId_662_);
lean_inc(v_typeIdOf_661_);
lean_inc(v_structs_660_);
lean_dec(v_s_659_);
v___x_669_ = lean_box(0);
v_isShared_670_ = v_isSharedCheck_677_;
goto v_resetjp_668_;
}
v_resetjp_668_:
{
lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_675_; 
lean_inc_n(v_a_658_, 2);
lean_inc_ref(v_e_657_);
v___x_671_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0___redArg(v_exprToStructId_662_, v_e_657_, v_a_658_);
v___x_672_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_672_, 0, v_e_657_);
lean_ctor_set(v___x_672_, 1, v_a_658_);
v___x_673_ = l_Lean_PersistentArray_push___redArg(v_exprToStructIdEntries_663_, v___x_672_);
if (v_isShared_670_ == 0)
{
lean_ctor_set(v___x_669_, 3, v___x_673_);
lean_ctor_set(v___x_669_, 2, v___x_671_);
v___x_675_ = v___x_669_;
goto v_reusejp_674_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v_structs_660_);
lean_ctor_set(v_reuseFailAlloc_676_, 1, v_typeIdOf_661_);
lean_ctor_set(v_reuseFailAlloc_676_, 2, v___x_671_);
lean_ctor_set(v_reuseFailAlloc_676_, 3, v___x_673_);
lean_ctor_set(v_reuseFailAlloc_676_, 4, v_forbiddenNatModules_664_);
lean_ctor_set(v_reuseFailAlloc_676_, 5, v_natStructs_665_);
lean_ctor_set(v_reuseFailAlloc_676_, 6, v_natTypeIdOf_666_);
lean_ctor_set(v_reuseFailAlloc_676_, 7, v_exprToNatStructId_667_);
v___x_675_ = v_reuseFailAlloc_676_;
goto v_reusejp_674_;
}
v_reusejp_674_:
{
return v___x_675_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0___boxed(lean_object* v_e_678_, lean_object* v_a_679_, lean_object* v_s_680_){
_start:
{
lean_object* v_res_681_; 
v_res_681_ = l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0(v_e_678_, v_a_679_, v_s_680_);
lean_dec(v_a_679_);
return v_res_681_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1(void){
_start:
{
lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_683_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__0));
v___x_684_ = l_Lean_stringToMessageData(v___x_683_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg(lean_object* v_e_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_){
_start:
{
lean_object* v___f_698_; lean_object* v___x_699_; 
lean_inc(v_a_686_);
lean_inc_ref(v_e_685_);
v___f_698_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_698_, 0, v_e_685_);
lean_closure_set(v___f_698_, 1, v_a_686_);
v___x_699_ = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_e_685_, v_a_687_, v_a_692_);
if (lean_ptr_tag(v___x_699_) == 0)
{
lean_object* v_a_700_; 
v_a_700_ = lean_ctor_get(v___x_699_, 0);
lean_inc(v_a_700_);
lean_dec_ref_known(v___x_699_, 1);
if (lean_obj_tag(v_a_700_) == 1)
{
lean_object* v_val_701_; uint8_t v___x_702_; 
lean_dec_ref(v___f_698_);
v_val_701_ = lean_ctor_get(v_a_700_, 0);
lean_inc(v_val_701_);
lean_dec_ref_known(v_a_700_, 1);
v___x_702_ = lean_nat_dec_eq(v_val_701_, v_a_686_);
lean_dec(v_val_701_);
if (v___x_702_ == 0)
{
lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; 
v___x_703_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1);
v___x_704_ = l_Lean_indentExpr(v_e_685_);
v___x_705_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_705_, 0, v___x_703_);
lean_ctor_set(v___x_705_, 1, v___x_704_);
v___x_706_ = l_Lean_Meta_Sym_getConfig___redArg(v_a_688_);
if (lean_ptr_tag(v___x_706_) == 0)
{
lean_object* v_a_707_; uint8_t v_verbose_708_; 
v_a_707_ = lean_ctor_get(v___x_706_, 0);
lean_inc(v_a_707_);
lean_dec_ref_known(v___x_706_, 1);
v_verbose_708_ = lean_ctor_get_uint8(v_a_707_, 0);
lean_dec(v_a_707_);
if (v_verbose_708_ == 0)
{
lean_dec_ref_known(v___x_705_, 2);
goto v___jp_695_;
}
else
{
lean_object* v___x_709_; 
v___x_709_ = l_Lean_Meta_Sym_reportIssue(v___x_705_, v_a_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
if (lean_ptr_tag(v___x_709_) == 0)
{
lean_dec_ref_known(v___x_709_, 1);
goto v___jp_695_;
}
else
{
return v___x_709_;
}
}
}
else
{
lean_object* v_a_710_; lean_object* v___x_712_; uint8_t v_isShared_713_; uint8_t v_isSharedCheck_717_; 
lean_dec_ref_known(v___x_705_, 2);
v_a_710_ = lean_ctor_get(v___x_706_, 0);
v_isSharedCheck_717_ = !lean_is_exclusive(v___x_706_);
if (v_isSharedCheck_717_ == 0)
{
v___x_712_ = v___x_706_;
v_isShared_713_ = v_isSharedCheck_717_;
goto v_resetjp_711_;
}
else
{
lean_inc(v_a_710_);
lean_dec(v___x_706_);
v___x_712_ = lean_box(0);
v_isShared_713_ = v_isSharedCheck_717_;
goto v_resetjp_711_;
}
v_resetjp_711_:
{
lean_object* v___x_715_; 
if (v_isShared_713_ == 0)
{
v___x_715_ = v___x_712_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v_a_710_);
v___x_715_ = v_reuseFailAlloc_716_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
return v___x_715_;
}
}
}
}
else
{
lean_dec_ref(v_e_685_);
goto v___jp_695_;
}
}
else
{
lean_object* v___x_718_; lean_object* v___x_719_; 
lean_dec(v_a_700_);
lean_dec_ref(v_e_685_);
v___x_718_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_719_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_718_, v___f_698_, v_a_687_);
return v___x_719_;
}
}
else
{
lean_object* v_a_720_; lean_object* v___x_722_; uint8_t v_isShared_723_; uint8_t v_isSharedCheck_727_; 
lean_dec_ref(v___f_698_);
lean_dec_ref(v_e_685_);
v_a_720_ = lean_ctor_get(v___x_699_, 0);
v_isSharedCheck_727_ = !lean_is_exclusive(v___x_699_);
if (v_isSharedCheck_727_ == 0)
{
v___x_722_ = v___x_699_;
v_isShared_723_ = v_isSharedCheck_727_;
goto v_resetjp_721_;
}
else
{
lean_inc(v_a_720_);
lean_dec(v___x_699_);
v___x_722_ = lean_box(0);
v_isShared_723_ = v_isSharedCheck_727_;
goto v_resetjp_721_;
}
v_resetjp_721_:
{
lean_object* v___x_725_; 
if (v_isShared_723_ == 0)
{
v___x_725_ = v___x_722_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_726_; 
v_reuseFailAlloc_726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_726_, 0, v_a_720_);
v___x_725_ = v_reuseFailAlloc_726_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
return v___x_725_;
}
}
}
v___jp_695_:
{
lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_696_ = lean_box(0);
v___x_697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_697_, 0, v___x_696_);
return v___x_697_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___boxed(lean_object* v_e_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_){
_start:
{
lean_object* v_res_738_; 
v_res_738_ = l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg(v_e_728_, v_a_729_, v_a_730_, v_a_731_, v_a_732_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
lean_dec(v_a_736_);
lean_dec_ref(v_a_735_);
lean_dec(v_a_734_);
lean_dec_ref(v_a_733_);
lean_dec(v_a_732_);
lean_dec_ref(v_a_731_);
lean_dec(v_a_730_);
lean_dec(v_a_729_);
return v_res_738_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId(lean_object* v_e_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_){
_start:
{
lean_object* v___x_752_; 
v___x_752_ = l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg(v_e_739_, v_a_740_, v_a_741_, v_a_745_, v_a_746_, v_a_747_, v_a_748_, v_a_749_, v_a_750_);
return v___x_752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___boxed(lean_object* v_e_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_){
_start:
{
lean_object* v_res_766_; 
v_res_766_ = l_Lean_Meta_Grind_Arith_Linear_setTermStructId(v_e_753_, v_a_754_, v_a_755_, v_a_756_, v_a_757_, v_a_758_, v_a_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_);
lean_dec(v_a_764_);
lean_dec_ref(v_a_763_);
lean_dec(v_a_762_);
lean_dec_ref(v_a_761_);
lean_dec(v_a_760_);
lean_dec_ref(v_a_759_);
lean_dec(v_a_758_);
lean_dec_ref(v_a_757_);
lean_dec(v_a_756_);
lean_dec(v_a_755_);
lean_dec(v_a_754_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0(lean_object* v_00_u03b2_767_, lean_object* v_x_768_, lean_object* v_x_769_, lean_object* v_x_770_){
_start:
{
lean_object* v___x_771_; 
v___x_771_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0___redArg(v_x_768_, v_x_769_, v_x_770_);
return v___x_771_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0(lean_object* v_00_u03b2_772_, lean_object* v_x_773_, size_t v_x_774_, size_t v_x_775_, lean_object* v_x_776_, lean_object* v_x_777_){
_start:
{
lean_object* v___x_778_; 
v___x_778_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_x_773_, v_x_774_, v_x_775_, v_x_776_, v_x_777_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___boxed(lean_object* v_00_u03b2_779_, lean_object* v_x_780_, lean_object* v_x_781_, lean_object* v_x_782_, lean_object* v_x_783_, lean_object* v_x_784_){
_start:
{
size_t v_x_6372__boxed_785_; size_t v_x_6373__boxed_786_; lean_object* v_res_787_; 
v_x_6372__boxed_785_ = lean_unbox_usize(v_x_781_);
lean_dec(v_x_781_);
v_x_6373__boxed_786_ = lean_unbox_usize(v_x_782_);
lean_dec(v_x_782_);
v_res_787_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0(v_00_u03b2_779_, v_x_780_, v_x_6372__boxed_785_, v_x_6373__boxed_786_, v_x_783_, v_x_784_);
return v_res_787_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_788_, lean_object* v_n_789_, lean_object* v_k_790_, lean_object* v_v_791_){
_start:
{
lean_object* v___x_792_; 
v___x_792_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1___redArg(v_n_789_, v_k_790_, v_v_791_);
return v___x_792_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_793_, size_t v_depth_794_, lean_object* v_keys_795_, lean_object* v_vals_796_, lean_object* v_heq_797_, lean_object* v_i_798_, lean_object* v_entries_799_){
_start:
{
lean_object* v___x_800_; 
v___x_800_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg(v_depth_794_, v_keys_795_, v_vals_796_, v_i_798_, v_entries_799_);
return v___x_800_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_801_, lean_object* v_depth_802_, lean_object* v_keys_803_, lean_object* v_vals_804_, lean_object* v_heq_805_, lean_object* v_i_806_, lean_object* v_entries_807_){
_start:
{
size_t v_depth_boxed_808_; lean_object* v_res_809_; 
v_depth_boxed_808_ = lean_unbox_usize(v_depth_802_);
lean_dec(v_depth_802_);
v_res_809_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2(v_00_u03b2_801_, v_depth_boxed_808_, v_keys_803_, v_vals_804_, v_heq_805_, v_i_806_, v_entries_807_);
lean_dec_ref(v_vals_804_);
lean_dec_ref(v_keys_803_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_810_, lean_object* v_x_811_, lean_object* v_x_812_, lean_object* v_x_813_, lean_object* v_x_814_){
_start:
{
lean_object* v___x_815_; 
v___x_815_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2___redArg(v_x_811_, v_x_812_, v_x_813_, v_x_814_);
return v___x_815_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0(lean_object* v_msgData_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_){
_start:
{
lean_object* v___x_822_; lean_object* v_env_823_; uint8_t v___x_824_; lean_object* v_env_825_; lean_object* v___x_826_; lean_object* v_toCold_827_; lean_object* v_mctx_828_; lean_object* v_lctx_829_; lean_object* v_options_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_822_ = lean_st_ref_get(v___y_820_);
v_env_823_ = lean_ctor_get(v___x_822_, 0);
lean_inc_ref(v_env_823_);
lean_dec(v___x_822_);
v___x_824_ = 0;
v_env_825_ = l_Lean_Environment_setRecordingDeps(v_env_823_, v___x_824_);
v___x_826_ = lean_st_ref_get(v___y_818_);
v_toCold_827_ = lean_ctor_get(v___y_819_, 0);
v_mctx_828_ = lean_ctor_get(v___x_826_, 0);
lean_inc_ref(v_mctx_828_);
lean_dec(v___x_826_);
v_lctx_829_ = lean_ctor_get(v___y_817_, 2);
v_options_830_ = lean_ctor_get(v_toCold_827_, 2);
lean_inc_ref(v_options_830_);
lean_inc_ref(v_lctx_829_);
v___x_831_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_831_, 0, v_env_825_);
lean_ctor_set(v___x_831_, 1, v_mctx_828_);
lean_ctor_set(v___x_831_, 2, v_lctx_829_);
lean_ctor_set(v___x_831_, 3, v_options_830_);
v___x_832_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_832_, 0, v___x_831_);
lean_ctor_set(v___x_832_, 1, v_msgData_816_);
v___x_833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_833_, 0, v___x_832_);
return v___x_833_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0___boxed(lean_object* v_msgData_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_){
_start:
{
lean_object* v_res_840_; 
v_res_840_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0(v_msgData_834_, v___y_835_, v___y_836_, v___y_837_, v___y_838_);
lean_dec(v___y_838_);
lean_dec_ref(v___y_837_);
lean_dec(v___y_836_);
lean_dec_ref(v___y_835_);
return v_res_840_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(lean_object* v_msg_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_){
_start:
{
lean_object* v_ref_847_; lean_object* v___x_848_; lean_object* v_a_849_; lean_object* v___x_851_; uint8_t v_isShared_852_; uint8_t v_isSharedCheck_857_; 
v_ref_847_ = lean_ctor_get(v___y_844_, 2);
v___x_848_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0(v_msg_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_);
v_a_849_ = lean_ctor_get(v___x_848_, 0);
v_isSharedCheck_857_ = !lean_is_exclusive(v___x_848_);
if (v_isSharedCheck_857_ == 0)
{
v___x_851_ = v___x_848_;
v_isShared_852_ = v_isSharedCheck_857_;
goto v_resetjp_850_;
}
else
{
lean_inc(v_a_849_);
lean_dec(v___x_848_);
v___x_851_ = lean_box(0);
v_isShared_852_ = v_isSharedCheck_857_;
goto v_resetjp_850_;
}
v_resetjp_850_:
{
lean_object* v___x_853_; lean_object* v___x_855_; 
lean_inc(v_ref_847_);
v___x_853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_853_, 0, v_ref_847_);
lean_ctor_set(v___x_853_, 1, v_a_849_);
if (v_isShared_852_ == 0)
{
lean_ctor_set_tag(v___x_851_, 1);
lean_ctor_set(v___x_851_, 0, v___x_853_);
v___x_855_ = v___x_851_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v___x_853_);
v___x_855_ = v_reuseFailAlloc_856_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
return v___x_855_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg___boxed(lean_object* v_msg_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_){
_start:
{
lean_object* v_res_864_; 
v_res_864_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v_msg_858_, v___y_859_, v___y_860_, v___y_861_, v___y_862_);
lean_dec(v___y_862_);
lean_dec_ref(v___y_861_);
lean_dec(v___y_860_);
lean_dec_ref(v___y_859_);
return v_res_864_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1(void){
_start:
{
lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_866_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__0));
v___x_867_ = l_Lean_stringToMessageData(v___x_866_);
return v___x_867_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst(lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_, lean_object* v_a_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_){
_start:
{
lean_object* v___x_880_; 
v___x_880_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_868_, v_a_869_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_, v_a_878_);
if (lean_ptr_tag(v___x_880_) == 0)
{
lean_object* v_a_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_892_; 
v_a_881_ = lean_ctor_get(v___x_880_, 0);
v_isSharedCheck_892_ = !lean_is_exclusive(v___x_880_);
if (v_isSharedCheck_892_ == 0)
{
v___x_883_ = v___x_880_;
v_isShared_884_ = v_isSharedCheck_892_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_a_881_);
lean_dec(v___x_880_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_892_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
lean_object* v_noNatDivInst_x3f_885_; 
v_noNatDivInst_x3f_885_ = lean_ctor_get(v_a_881_, 11);
lean_inc(v_noNatDivInst_x3f_885_);
lean_dec(v_a_881_);
if (lean_obj_tag(v_noNatDivInst_x3f_885_) == 1)
{
lean_object* v_val_886_; lean_object* v___x_888_; 
v_val_886_ = lean_ctor_get(v_noNatDivInst_x3f_885_, 0);
lean_inc(v_val_886_);
lean_dec_ref_known(v_noNatDivInst_x3f_885_, 1);
if (v_isShared_884_ == 0)
{
lean_ctor_set(v___x_883_, 0, v_val_886_);
v___x_888_ = v___x_883_;
goto v_reusejp_887_;
}
else
{
lean_object* v_reuseFailAlloc_889_; 
v_reuseFailAlloc_889_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_889_, 0, v_val_886_);
v___x_888_ = v_reuseFailAlloc_889_;
goto v_reusejp_887_;
}
v_reusejp_887_:
{
return v___x_888_;
}
}
else
{
lean_object* v___x_890_; lean_object* v___x_891_; 
lean_dec(v_noNatDivInst_x3f_885_);
lean_del_object(v___x_883_);
v___x_890_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1);
v___x_891_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_890_, v_a_875_, v_a_876_, v_a_877_, v_a_878_);
return v___x_891_;
}
}
}
else
{
lean_object* v_a_893_; lean_object* v___x_895_; uint8_t v_isShared_896_; uint8_t v_isSharedCheck_900_; 
v_a_893_ = lean_ctor_get(v___x_880_, 0);
v_isSharedCheck_900_ = !lean_is_exclusive(v___x_880_);
if (v_isSharedCheck_900_ == 0)
{
v___x_895_ = v___x_880_;
v_isShared_896_ = v_isSharedCheck_900_;
goto v_resetjp_894_;
}
else
{
lean_inc(v_a_893_);
lean_dec(v___x_880_);
v___x_895_ = lean_box(0);
v_isShared_896_ = v_isSharedCheck_900_;
goto v_resetjp_894_;
}
v_resetjp_894_:
{
lean_object* v___x_898_; 
if (v_isShared_896_ == 0)
{
v___x_898_ = v___x_895_;
goto v_reusejp_897_;
}
else
{
lean_object* v_reuseFailAlloc_899_; 
v_reuseFailAlloc_899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_899_, 0, v_a_893_);
v___x_898_ = v_reuseFailAlloc_899_;
goto v_reusejp_897_;
}
v_reusejp_897_:
{
return v___x_898_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___boxed(lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_){
_start:
{
lean_object* v_res_913_; 
v_res_913_ = l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst(v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_, v_a_907_, v_a_908_, v_a_909_, v_a_910_, v_a_911_);
lean_dec(v_a_911_);
lean_dec_ref(v_a_910_);
lean_dec(v_a_909_);
lean_dec_ref(v_a_908_);
lean_dec(v_a_907_);
lean_dec_ref(v_a_906_);
lean_dec(v_a_905_);
lean_dec_ref(v_a_904_);
lean_dec(v_a_903_);
lean_dec(v_a_902_);
lean_dec(v_a_901_);
return v_res_913_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0(lean_object* v_00_u03b1_914_, lean_object* v_msg_915_, lean_object* v___y_916_, lean_object* v___y_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_){
_start:
{
lean_object* v___x_928_; 
v___x_928_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v_msg_915_, v___y_923_, v___y_924_, v___y_925_, v___y_926_);
return v___x_928_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___boxed(lean_object* v_00_u03b1_929_, lean_object* v_msg_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_){
_start:
{
lean_object* v_res_943_; 
v_res_943_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0(v_00_u03b1_929_, v_msg_930_, v___y_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_);
lean_dec(v___y_941_);
lean_dec_ref(v___y_940_);
lean_dec(v___y_939_);
lean_dec_ref(v___y_938_);
lean_dec(v___y_937_);
lean_dec_ref(v___y_936_);
lean_dec(v___y_935_);
lean_dec_ref(v___y_934_);
lean_dec(v___y_933_);
lean_dec(v___y_932_);
lean_dec(v___y_931_);
return v_res_943_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1(void){
_start:
{
lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_945_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__0));
v___x_946_ = l_Lean_stringToMessageData(v___x_945_);
return v___x_946_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLEInst(lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_){
_start:
{
lean_object* v___x_959_; 
v___x_959_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_947_, v_a_948_, v_a_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
if (lean_ptr_tag(v___x_959_) == 0)
{
lean_object* v_a_960_; lean_object* v___x_962_; uint8_t v_isShared_963_; uint8_t v_isSharedCheck_971_; 
v_a_960_ = lean_ctor_get(v___x_959_, 0);
v_isSharedCheck_971_ = !lean_is_exclusive(v___x_959_);
if (v_isSharedCheck_971_ == 0)
{
v___x_962_ = v___x_959_;
v_isShared_963_ = v_isSharedCheck_971_;
goto v_resetjp_961_;
}
else
{
lean_inc(v_a_960_);
lean_dec(v___x_959_);
v___x_962_ = lean_box(0);
v_isShared_963_ = v_isSharedCheck_971_;
goto v_resetjp_961_;
}
v_resetjp_961_:
{
lean_object* v_leInst_x3f_964_; 
v_leInst_x3f_964_ = lean_ctor_get(v_a_960_, 5);
lean_inc(v_leInst_x3f_964_);
lean_dec(v_a_960_);
if (lean_obj_tag(v_leInst_x3f_964_) == 1)
{
lean_object* v_val_965_; lean_object* v___x_967_; 
v_val_965_ = lean_ctor_get(v_leInst_x3f_964_, 0);
lean_inc(v_val_965_);
lean_dec_ref_known(v_leInst_x3f_964_, 1);
if (v_isShared_963_ == 0)
{
lean_ctor_set(v___x_962_, 0, v_val_965_);
v___x_967_ = v___x_962_;
goto v_reusejp_966_;
}
else
{
lean_object* v_reuseFailAlloc_968_; 
v_reuseFailAlloc_968_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_968_, 0, v_val_965_);
v___x_967_ = v_reuseFailAlloc_968_;
goto v_reusejp_966_;
}
v_reusejp_966_:
{
return v___x_967_;
}
}
else
{
lean_object* v___x_969_; lean_object* v___x_970_; 
lean_dec(v_leInst_x3f_964_);
lean_del_object(v___x_962_);
v___x_969_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1);
v___x_970_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_969_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
return v___x_970_;
}
}
}
else
{
lean_object* v_a_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_979_; 
v_a_972_ = lean_ctor_get(v___x_959_, 0);
v_isSharedCheck_979_ = !lean_is_exclusive(v___x_959_);
if (v_isSharedCheck_979_ == 0)
{
v___x_974_ = v___x_959_;
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_a_972_);
lean_dec(v___x_959_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
lean_object* v___x_977_; 
if (v_isShared_975_ == 0)
{
v___x_977_ = v___x_974_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_a_972_);
v___x_977_ = v_reuseFailAlloc_978_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
return v___x_977_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLEInst___boxed(lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_, lean_object* v_a_987_, lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_){
_start:
{
lean_object* v_res_992_; 
v_res_992_ = l_Lean_Meta_Grind_Arith_Linear_getLEInst(v_a_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_, v_a_985_, v_a_986_, v_a_987_, v_a_988_, v_a_989_, v_a_990_);
lean_dec(v_a_990_);
lean_dec_ref(v_a_989_);
lean_dec(v_a_988_);
lean_dec_ref(v_a_987_);
lean_dec(v_a_986_);
lean_dec_ref(v_a_985_);
lean_dec(v_a_984_);
lean_dec_ref(v_a_983_);
lean_dec(v_a_982_);
lean_dec(v_a_981_);
lean_dec(v_a_980_);
return v_res_992_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1(void){
_start:
{
lean_object* v___x_994_; lean_object* v___x_995_; 
v___x_994_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__0));
v___x_995_ = l_Lean_stringToMessageData(v___x_994_);
return v___x_995_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLTInst(lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_, lean_object* v_a_1006_){
_start:
{
lean_object* v___x_1008_; 
v___x_1008_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_996_, v_a_997_, v_a_998_, v_a_999_, v_a_1000_, v_a_1001_, v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
if (lean_ptr_tag(v___x_1008_) == 0)
{
lean_object* v_a_1009_; lean_object* v___x_1011_; uint8_t v_isShared_1012_; uint8_t v_isSharedCheck_1020_; 
v_a_1009_ = lean_ctor_get(v___x_1008_, 0);
v_isSharedCheck_1020_ = !lean_is_exclusive(v___x_1008_);
if (v_isSharedCheck_1020_ == 0)
{
v___x_1011_ = v___x_1008_;
v_isShared_1012_ = v_isSharedCheck_1020_;
goto v_resetjp_1010_;
}
else
{
lean_inc(v_a_1009_);
lean_dec(v___x_1008_);
v___x_1011_ = lean_box(0);
v_isShared_1012_ = v_isSharedCheck_1020_;
goto v_resetjp_1010_;
}
v_resetjp_1010_:
{
lean_object* v_ltInst_x3f_1013_; 
v_ltInst_x3f_1013_ = lean_ctor_get(v_a_1009_, 6);
lean_inc(v_ltInst_x3f_1013_);
lean_dec(v_a_1009_);
if (lean_obj_tag(v_ltInst_x3f_1013_) == 1)
{
lean_object* v_val_1014_; lean_object* v___x_1016_; 
v_val_1014_ = lean_ctor_get(v_ltInst_x3f_1013_, 0);
lean_inc(v_val_1014_);
lean_dec_ref_known(v_ltInst_x3f_1013_, 1);
if (v_isShared_1012_ == 0)
{
lean_ctor_set(v___x_1011_, 0, v_val_1014_);
v___x_1016_ = v___x_1011_;
goto v_reusejp_1015_;
}
else
{
lean_object* v_reuseFailAlloc_1017_; 
v_reuseFailAlloc_1017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1017_, 0, v_val_1014_);
v___x_1016_ = v_reuseFailAlloc_1017_;
goto v_reusejp_1015_;
}
v_reusejp_1015_:
{
return v___x_1016_;
}
}
else
{
lean_object* v___x_1018_; lean_object* v___x_1019_; 
lean_dec(v_ltInst_x3f_1013_);
lean_del_object(v___x_1011_);
v___x_1018_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1);
v___x_1019_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1018_, v_a_1003_, v_a_1004_, v_a_1005_, v_a_1006_);
return v___x_1019_;
}
}
}
else
{
lean_object* v_a_1021_; lean_object* v___x_1023_; uint8_t v_isShared_1024_; uint8_t v_isSharedCheck_1028_; 
v_a_1021_ = lean_ctor_get(v___x_1008_, 0);
v_isSharedCheck_1028_ = !lean_is_exclusive(v___x_1008_);
if (v_isSharedCheck_1028_ == 0)
{
v___x_1023_ = v___x_1008_;
v_isShared_1024_ = v_isSharedCheck_1028_;
goto v_resetjp_1022_;
}
else
{
lean_inc(v_a_1021_);
lean_dec(v___x_1008_);
v___x_1023_ = lean_box(0);
v_isShared_1024_ = v_isSharedCheck_1028_;
goto v_resetjp_1022_;
}
v_resetjp_1022_:
{
lean_object* v___x_1026_; 
if (v_isShared_1024_ == 0)
{
v___x_1026_ = v___x_1023_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v_a_1021_);
v___x_1026_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
return v___x_1026_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLTInst___boxed(lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_){
_start:
{
lean_object* v_res_1041_; 
v_res_1041_ = l_Lean_Meta_Grind_Arith_Linear_getLTInst(v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_, v_a_1039_);
lean_dec(v_a_1039_);
lean_dec_ref(v_a_1038_);
lean_dec(v_a_1037_);
lean_dec_ref(v_a_1036_);
lean_dec(v_a_1035_);
lean_dec_ref(v_a_1034_);
lean_dec(v_a_1033_);
lean_dec_ref(v_a_1032_);
lean_dec(v_a_1031_);
lean_dec(v_a_1030_);
lean_dec(v_a_1029_);
return v_res_1041_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1(void){
_start:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__0));
v___x_1044_ = l_Lean_stringToMessageData(v___x_1043_);
return v___x_1044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst(lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_){
_start:
{
lean_object* v___x_1057_; 
v___x_1057_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_);
if (lean_ptr_tag(v___x_1057_) == 0)
{
lean_object* v_a_1058_; lean_object* v___x_1060_; uint8_t v_isShared_1061_; uint8_t v_isSharedCheck_1069_; 
v_a_1058_ = lean_ctor_get(v___x_1057_, 0);
v_isSharedCheck_1069_ = !lean_is_exclusive(v___x_1057_);
if (v_isSharedCheck_1069_ == 0)
{
v___x_1060_ = v___x_1057_;
v_isShared_1061_ = v_isSharedCheck_1069_;
goto v_resetjp_1059_;
}
else
{
lean_inc(v_a_1058_);
lean_dec(v___x_1057_);
v___x_1060_ = lean_box(0);
v_isShared_1061_ = v_isSharedCheck_1069_;
goto v_resetjp_1059_;
}
v_resetjp_1059_:
{
lean_object* v_lawfulOrderLTInst_x3f_1062_; 
v_lawfulOrderLTInst_x3f_1062_ = lean_ctor_get(v_a_1058_, 7);
lean_inc(v_lawfulOrderLTInst_x3f_1062_);
lean_dec(v_a_1058_);
if (lean_obj_tag(v_lawfulOrderLTInst_x3f_1062_) == 1)
{
lean_object* v_val_1063_; lean_object* v___x_1065_; 
v_val_1063_ = lean_ctor_get(v_lawfulOrderLTInst_x3f_1062_, 0);
lean_inc(v_val_1063_);
lean_dec_ref_known(v_lawfulOrderLTInst_x3f_1062_, 1);
if (v_isShared_1061_ == 0)
{
lean_ctor_set(v___x_1060_, 0, v_val_1063_);
v___x_1065_ = v___x_1060_;
goto v_reusejp_1064_;
}
else
{
lean_object* v_reuseFailAlloc_1066_; 
v_reuseFailAlloc_1066_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1066_, 0, v_val_1063_);
v___x_1065_ = v_reuseFailAlloc_1066_;
goto v_reusejp_1064_;
}
v_reusejp_1064_:
{
return v___x_1065_;
}
}
else
{
lean_object* v___x_1067_; lean_object* v___x_1068_; 
lean_dec(v_lawfulOrderLTInst_x3f_1062_);
lean_del_object(v___x_1060_);
v___x_1067_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1);
v___x_1068_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1067_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_);
return v___x_1068_;
}
}
}
else
{
lean_object* v_a_1070_; lean_object* v___x_1072_; uint8_t v_isShared_1073_; uint8_t v_isSharedCheck_1077_; 
v_a_1070_ = lean_ctor_get(v___x_1057_, 0);
v_isSharedCheck_1077_ = !lean_is_exclusive(v___x_1057_);
if (v_isSharedCheck_1077_ == 0)
{
v___x_1072_ = v___x_1057_;
v_isShared_1073_ = v_isSharedCheck_1077_;
goto v_resetjp_1071_;
}
else
{
lean_inc(v_a_1070_);
lean_dec(v___x_1057_);
v___x_1072_ = lean_box(0);
v_isShared_1073_ = v_isSharedCheck_1077_;
goto v_resetjp_1071_;
}
v_resetjp_1071_:
{
lean_object* v___x_1075_; 
if (v_isShared_1073_ == 0)
{
v___x_1075_ = v___x_1072_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1076_; 
v_reuseFailAlloc_1076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1076_, 0, v_a_1070_);
v___x_1075_ = v_reuseFailAlloc_1076_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
return v___x_1075_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___boxed(lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_){
_start:
{
lean_object* v_res_1090_; 
v_res_1090_ = l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst(v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_);
lean_dec(v_a_1088_);
lean_dec_ref(v_a_1087_);
lean_dec(v_a_1086_);
lean_dec_ref(v_a_1085_);
lean_dec(v_a_1084_);
lean_dec_ref(v_a_1083_);
lean_dec(v_a_1082_);
lean_dec_ref(v_a_1081_);
lean_dec(v_a_1080_);
lean_dec(v_a_1079_);
lean_dec(v_a_1078_);
return v_res_1090_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1(void){
_start:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; 
v___x_1092_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__0));
v___x_1093_ = l_Lean_stringToMessageData(v___x_1092_);
return v___x_1093_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst(lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_){
_start:
{
lean_object* v___x_1106_; 
v___x_1106_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_, v_a_1098_, v_a_1099_, v_a_1100_, v_a_1101_, v_a_1102_, v_a_1103_, v_a_1104_);
if (lean_ptr_tag(v___x_1106_) == 0)
{
lean_object* v_a_1107_; lean_object* v___x_1109_; uint8_t v_isShared_1110_; uint8_t v_isSharedCheck_1118_; 
v_a_1107_ = lean_ctor_get(v___x_1106_, 0);
v_isSharedCheck_1118_ = !lean_is_exclusive(v___x_1106_);
if (v_isSharedCheck_1118_ == 0)
{
v___x_1109_ = v___x_1106_;
v_isShared_1110_ = v_isSharedCheck_1118_;
goto v_resetjp_1108_;
}
else
{
lean_inc(v_a_1107_);
lean_dec(v___x_1106_);
v___x_1109_ = lean_box(0);
v_isShared_1110_ = v_isSharedCheck_1118_;
goto v_resetjp_1108_;
}
v_resetjp_1108_:
{
lean_object* v_isPreorderInst_x3f_1111_; 
v_isPreorderInst_x3f_1111_ = lean_ctor_get(v_a_1107_, 8);
lean_inc(v_isPreorderInst_x3f_1111_);
lean_dec(v_a_1107_);
if (lean_obj_tag(v_isPreorderInst_x3f_1111_) == 1)
{
lean_object* v_val_1112_; lean_object* v___x_1114_; 
v_val_1112_ = lean_ctor_get(v_isPreorderInst_x3f_1111_, 0);
lean_inc(v_val_1112_);
lean_dec_ref_known(v_isPreorderInst_x3f_1111_, 1);
if (v_isShared_1110_ == 0)
{
lean_ctor_set(v___x_1109_, 0, v_val_1112_);
v___x_1114_ = v___x_1109_;
goto v_reusejp_1113_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v_val_1112_);
v___x_1114_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1113_;
}
v_reusejp_1113_:
{
return v___x_1114_;
}
}
else
{
lean_object* v___x_1116_; lean_object* v___x_1117_; 
lean_dec(v_isPreorderInst_x3f_1111_);
lean_del_object(v___x_1109_);
v___x_1116_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1);
v___x_1117_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1116_, v_a_1101_, v_a_1102_, v_a_1103_, v_a_1104_);
return v___x_1117_;
}
}
}
else
{
lean_object* v_a_1119_; lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1126_; 
v_a_1119_ = lean_ctor_get(v___x_1106_, 0);
v_isSharedCheck_1126_ = !lean_is_exclusive(v___x_1106_);
if (v_isSharedCheck_1126_ == 0)
{
v___x_1121_ = v___x_1106_;
v_isShared_1122_ = v_isSharedCheck_1126_;
goto v_resetjp_1120_;
}
else
{
lean_inc(v_a_1119_);
lean_dec(v___x_1106_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1126_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
lean_object* v___x_1124_; 
if (v_isShared_1122_ == 0)
{
v___x_1124_ = v___x_1121_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v_a_1119_);
v___x_1124_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
return v___x_1124_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___boxed(lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_){
_start:
{
lean_object* v_res_1139_; 
v_res_1139_ = l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst(v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_);
lean_dec(v_a_1137_);
lean_dec_ref(v_a_1136_);
lean_dec(v_a_1135_);
lean_dec_ref(v_a_1134_);
lean_dec(v_a_1133_);
lean_dec_ref(v_a_1132_);
lean_dec(v_a_1131_);
lean_dec_ref(v_a_1130_);
lean_dec(v_a_1129_);
lean_dec(v_a_1128_);
lean_dec(v_a_1127_);
return v_res_1139_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1(void){
_start:
{
lean_object* v___x_1141_; lean_object* v___x_1142_; 
v___x_1141_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__0));
v___x_1142_ = l_Lean_stringToMessageData(v___x_1141_);
return v___x_1142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst(lean_object* v_a_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_){
_start:
{
lean_object* v___x_1155_; 
v___x_1155_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1143_, v_a_1144_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_, v_a_1149_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_);
if (lean_ptr_tag(v___x_1155_) == 0)
{
lean_object* v_a_1156_; lean_object* v___x_1158_; uint8_t v_isShared_1159_; uint8_t v_isSharedCheck_1167_; 
v_a_1156_ = lean_ctor_get(v___x_1155_, 0);
v_isSharedCheck_1167_ = !lean_is_exclusive(v___x_1155_);
if (v_isSharedCheck_1167_ == 0)
{
v___x_1158_ = v___x_1155_;
v_isShared_1159_ = v_isSharedCheck_1167_;
goto v_resetjp_1157_;
}
else
{
lean_inc(v_a_1156_);
lean_dec(v___x_1155_);
v___x_1158_ = lean_box(0);
v_isShared_1159_ = v_isSharedCheck_1167_;
goto v_resetjp_1157_;
}
v_resetjp_1157_:
{
lean_object* v_orderedAddInst_x3f_1160_; 
v_orderedAddInst_x3f_1160_ = lean_ctor_get(v_a_1156_, 9);
lean_inc(v_orderedAddInst_x3f_1160_);
lean_dec(v_a_1156_);
if (lean_obj_tag(v_orderedAddInst_x3f_1160_) == 1)
{
lean_object* v_val_1161_; lean_object* v___x_1163_; 
v_val_1161_ = lean_ctor_get(v_orderedAddInst_x3f_1160_, 0);
lean_inc(v_val_1161_);
lean_dec_ref_known(v_orderedAddInst_x3f_1160_, 1);
if (v_isShared_1159_ == 0)
{
lean_ctor_set(v___x_1158_, 0, v_val_1161_);
v___x_1163_ = v___x_1158_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1164_; 
v_reuseFailAlloc_1164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1164_, 0, v_val_1161_);
v___x_1163_ = v_reuseFailAlloc_1164_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
return v___x_1163_;
}
}
else
{
lean_object* v___x_1165_; lean_object* v___x_1166_; 
lean_dec(v_orderedAddInst_x3f_1160_);
lean_del_object(v___x_1158_);
v___x_1165_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1);
v___x_1166_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1165_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_);
return v___x_1166_;
}
}
}
else
{
lean_object* v_a_1168_; lean_object* v___x_1170_; uint8_t v_isShared_1171_; uint8_t v_isSharedCheck_1175_; 
v_a_1168_ = lean_ctor_get(v___x_1155_, 0);
v_isSharedCheck_1175_ = !lean_is_exclusive(v___x_1155_);
if (v_isSharedCheck_1175_ == 0)
{
v___x_1170_ = v___x_1155_;
v_isShared_1171_ = v_isSharedCheck_1175_;
goto v_resetjp_1169_;
}
else
{
lean_inc(v_a_1168_);
lean_dec(v___x_1155_);
v___x_1170_ = lean_box(0);
v_isShared_1171_ = v_isSharedCheck_1175_;
goto v_resetjp_1169_;
}
v_resetjp_1169_:
{
lean_object* v___x_1173_; 
if (v_isShared_1171_ == 0)
{
v___x_1173_ = v___x_1170_;
goto v_reusejp_1172_;
}
else
{
lean_object* v_reuseFailAlloc_1174_; 
v_reuseFailAlloc_1174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1174_, 0, v_a_1168_);
v___x_1173_ = v_reuseFailAlloc_1174_;
goto v_reusejp_1172_;
}
v_reusejp_1172_:
{
return v___x_1173_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___boxed(lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_){
_start:
{
lean_object* v_res_1188_; 
v_res_1188_ = l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst(v_a_1176_, v_a_1177_, v_a_1178_, v_a_1179_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_);
lean_dec(v_a_1186_);
lean_dec_ref(v_a_1185_);
lean_dec(v_a_1184_);
lean_dec_ref(v_a_1183_);
lean_dec(v_a_1182_);
lean_dec_ref(v_a_1181_);
lean_dec(v_a_1180_);
lean_dec_ref(v_a_1179_);
lean_dec(v_a_1178_);
lean_dec(v_a_1177_);
lean_dec(v_a_1176_);
return v_res_1188_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd(lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_){
_start:
{
lean_object* v___x_1201_; 
v___x_1201_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_, v_a_1199_);
if (lean_ptr_tag(v___x_1201_) == 0)
{
lean_object* v_a_1202_; lean_object* v___x_1204_; uint8_t v_isShared_1205_; uint8_t v_isSharedCheck_1217_; 
v_a_1202_ = lean_ctor_get(v___x_1201_, 0);
v_isSharedCheck_1217_ = !lean_is_exclusive(v___x_1201_);
if (v_isSharedCheck_1217_ == 0)
{
v___x_1204_ = v___x_1201_;
v_isShared_1205_ = v_isSharedCheck_1217_;
goto v_resetjp_1203_;
}
else
{
lean_inc(v_a_1202_);
lean_dec(v___x_1201_);
v___x_1204_ = lean_box(0);
v_isShared_1205_ = v_isSharedCheck_1217_;
goto v_resetjp_1203_;
}
v_resetjp_1203_:
{
lean_object* v_orderedAddInst_x3f_1206_; 
v_orderedAddInst_x3f_1206_ = lean_ctor_get(v_a_1202_, 9);
lean_inc(v_orderedAddInst_x3f_1206_);
lean_dec(v_a_1202_);
if (!lean_is_scalar(v_orderedAddInst_x3f_1206_))
{
uint8_t v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1215_; 
lean_dec_ref_known(v_orderedAddInst_x3f_1206_, 1);
v___x_1212_ = 1;
v___x_1213_ = lean_box(v___x_1212_);
if (v_isShared_1205_ == 0)
{
lean_ctor_set(v___x_1204_, 0, v___x_1213_);
v___x_1215_ = v___x_1204_;
goto v_reusejp_1214_;
}
else
{
lean_object* v_reuseFailAlloc_1216_; 
v_reuseFailAlloc_1216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1216_, 0, v___x_1213_);
v___x_1215_ = v_reuseFailAlloc_1216_;
goto v_reusejp_1214_;
}
v_reusejp_1214_:
{
return v___x_1215_;
}
}
else
{
uint8_t v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1210_; 
v___x_1207_ = 0;
v___x_1208_ = lean_box(v___x_1207_);
if (v_isShared_1205_ == 0)
{
lean_ctor_set(v___x_1204_, 0, v___x_1208_);
v___x_1210_ = v___x_1204_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___x_1208_);
v___x_1210_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
return v___x_1210_;
}
}
}
}
else
{
lean_object* v_a_1218_; lean_object* v___x_1220_; uint8_t v_isShared_1221_; uint8_t v_isSharedCheck_1225_; 
v_a_1218_ = lean_ctor_get(v___x_1201_, 0);
v_isSharedCheck_1225_ = !lean_is_exclusive(v___x_1201_);
if (v_isSharedCheck_1225_ == 0)
{
v___x_1220_ = v___x_1201_;
v_isShared_1221_ = v_isSharedCheck_1225_;
goto v_resetjp_1219_;
}
else
{
lean_inc(v_a_1218_);
lean_dec(v___x_1201_);
v___x_1220_ = lean_box(0);
v_isShared_1221_ = v_isSharedCheck_1225_;
goto v_resetjp_1219_;
}
v_resetjp_1219_:
{
lean_object* v___x_1223_; 
if (v_isShared_1221_ == 0)
{
v___x_1223_ = v___x_1220_;
goto v_reusejp_1222_;
}
else
{
lean_object* v_reuseFailAlloc_1224_; 
v_reuseFailAlloc_1224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1224_, 0, v_a_1218_);
v___x_1223_ = v_reuseFailAlloc_1224_;
goto v_reusejp_1222_;
}
v_reusejp_1222_:
{
return v___x_1223_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd___boxed(lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_, lean_object* v_a_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_){
_start:
{
lean_object* v_res_1238_; 
v_res_1238_ = l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd(v_a_1226_, v_a_1227_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_, v_a_1233_, v_a_1234_, v_a_1235_, v_a_1236_);
lean_dec(v_a_1236_);
lean_dec_ref(v_a_1235_);
lean_dec(v_a_1234_);
lean_dec_ref(v_a_1233_);
lean_dec(v_a_1232_);
lean_dec_ref(v_a_1231_);
lean_dec(v_a_1230_);
lean_dec_ref(v_a_1229_);
lean_dec(v_a_1228_);
lean_dec(v_a_1227_);
lean_dec(v_a_1226_);
return v_res_1238_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg___lam__0(lean_object* v_toPure_1239_, lean_object* v_inst_1240_, lean_object* v_inst_1241_, lean_object* v_____do__lift_1242_){
_start:
{
lean_object* v_ltFn_x3f_1243_; 
v_ltFn_x3f_1243_ = lean_ctor_get(v_____do__lift_1242_, 21);
lean_inc(v_ltFn_x3f_1243_);
lean_dec_ref(v_____do__lift_1242_);
if (lean_obj_tag(v_ltFn_x3f_1243_) == 1)
{
lean_object* v_val_1244_; lean_object* v___x_1245_; 
lean_dec_ref(v_inst_1241_);
lean_dec_ref(v_inst_1240_);
v_val_1244_ = lean_ctor_get(v_ltFn_x3f_1243_, 0);
lean_inc(v_val_1244_);
lean_dec_ref_known(v_ltFn_x3f_1243_, 1);
v___x_1245_ = lean_apply_2(v_toPure_1239_, lean_box(0), v_val_1244_);
return v___x_1245_;
}
else
{
lean_object* v___x_1246_; lean_object* v___x_1247_; 
lean_dec(v_ltFn_x3f_1243_);
lean_dec(v_toPure_1239_);
v___x_1246_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1);
v___x_1247_ = l_Lean_throwError___redArg(v_inst_1240_, v_inst_1241_, v___x_1246_);
return v___x_1247_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg(lean_object* v_inst_1248_, lean_object* v_inst_1249_, lean_object* v_inst_1250_){
_start:
{
lean_object* v_toApplicative_1251_; lean_object* v_toBind_1252_; lean_object* v_toPure_1253_; lean_object* v___f_1254_; lean_object* v___x_1255_; 
v_toApplicative_1251_ = lean_ctor_get(v_inst_1248_, 0);
v_toBind_1252_ = lean_ctor_get(v_inst_1248_, 1);
lean_inc(v_toBind_1252_);
v_toPure_1253_ = lean_ctor_get(v_toApplicative_1251_, 1);
lean_inc(v_toPure_1253_);
v___f_1254_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1254_, 0, v_toPure_1253_);
lean_closure_set(v___f_1254_, 1, v_inst_1248_);
lean_closure_set(v___f_1254_, 2, v_inst_1249_);
v___x_1255_ = lean_apply_4(v_toBind_1252_, lean_box(0), lean_box(0), v_inst_1250_, v___f_1254_);
return v___x_1255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn(lean_object* v_m_1256_, lean_object* v_inst_1257_, lean_object* v_inst_1258_, lean_object* v_inst_1259_){
_start:
{
lean_object* v___x_1260_; 
v___x_1260_ = l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg(v_inst_1257_, v_inst_1258_, v_inst_1259_);
return v___x_1260_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1262_; lean_object* v___x_1263_; 
v___x_1262_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__0));
v___x_1263_ = l_Lean_stringToMessageData(v___x_1262_);
return v___x_1263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0(lean_object* v_toPure_1264_, lean_object* v_inst_1265_, lean_object* v_inst_1266_, lean_object* v_____do__lift_1267_){
_start:
{
lean_object* v_leFn_x3f_1268_; 
v_leFn_x3f_1268_ = lean_ctor_get(v_____do__lift_1267_, 20);
lean_inc(v_leFn_x3f_1268_);
lean_dec_ref(v_____do__lift_1267_);
if (lean_obj_tag(v_leFn_x3f_1268_) == 1)
{
lean_object* v_val_1269_; lean_object* v___x_1270_; 
lean_dec_ref(v_inst_1266_);
lean_dec_ref(v_inst_1265_);
v_val_1269_ = lean_ctor_get(v_leFn_x3f_1268_, 0);
lean_inc(v_val_1269_);
lean_dec_ref_known(v_leFn_x3f_1268_, 1);
v___x_1270_ = lean_apply_2(v_toPure_1264_, lean_box(0), v_val_1269_);
return v___x_1270_;
}
else
{
lean_object* v___x_1271_; lean_object* v___x_1272_; 
lean_dec(v_leFn_x3f_1268_);
lean_dec(v_toPure_1264_);
v___x_1271_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1);
v___x_1272_ = l_Lean_throwError___redArg(v_inst_1265_, v_inst_1266_, v___x_1271_);
return v___x_1272_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg(lean_object* v_inst_1273_, lean_object* v_inst_1274_, lean_object* v_inst_1275_){
_start:
{
lean_object* v_toApplicative_1276_; lean_object* v_toBind_1277_; lean_object* v_toPure_1278_; lean_object* v___f_1279_; lean_object* v___x_1280_; 
v_toApplicative_1276_ = lean_ctor_get(v_inst_1273_, 0);
v_toBind_1277_ = lean_ctor_get(v_inst_1273_, 1);
lean_inc(v_toBind_1277_);
v_toPure_1278_ = lean_ctor_get(v_toApplicative_1276_, 1);
lean_inc(v_toPure_1278_);
v___f_1279_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1279_, 0, v_toPure_1278_);
lean_closure_set(v___f_1279_, 1, v_inst_1273_);
lean_closure_set(v___f_1279_, 2, v_inst_1274_);
v___x_1280_ = lean_apply_4(v_toBind_1277_, lean_box(0), lean_box(0), v_inst_1275_, v___f_1279_);
return v___x_1280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn(lean_object* v_m_1281_, lean_object* v_inst_1282_, lean_object* v_inst_1283_, lean_object* v_inst_1284_){
_start:
{
lean_object* v___x_1285_; 
v___x_1285_ = l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg(v_inst_1282_, v_inst_1283_, v_inst_1284_);
return v___x_1285_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1(void){
_start:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; 
v___x_1287_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__0));
v___x_1288_ = l_Lean_stringToMessageData(v___x_1287_);
return v___x_1288_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst(lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_){
_start:
{
lean_object* v___x_1301_; 
v___x_1301_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
if (lean_ptr_tag(v___x_1301_) == 0)
{
lean_object* v_a_1302_; lean_object* v___x_1304_; uint8_t v_isShared_1305_; uint8_t v_isSharedCheck_1313_; 
v_a_1302_ = lean_ctor_get(v___x_1301_, 0);
v_isSharedCheck_1313_ = !lean_is_exclusive(v___x_1301_);
if (v_isSharedCheck_1313_ == 0)
{
v___x_1304_ = v___x_1301_;
v_isShared_1305_ = v_isSharedCheck_1313_;
goto v_resetjp_1303_;
}
else
{
lean_inc(v_a_1302_);
lean_dec(v___x_1301_);
v___x_1304_ = lean_box(0);
v_isShared_1305_ = v_isSharedCheck_1313_;
goto v_resetjp_1303_;
}
v_resetjp_1303_:
{
lean_object* v_isLinearInst_x3f_1306_; 
v_isLinearInst_x3f_1306_ = lean_ctor_get(v_a_1302_, 10);
lean_inc(v_isLinearInst_x3f_1306_);
lean_dec(v_a_1302_);
if (lean_obj_tag(v_isLinearInst_x3f_1306_) == 1)
{
lean_object* v_val_1307_; lean_object* v___x_1309_; 
v_val_1307_ = lean_ctor_get(v_isLinearInst_x3f_1306_, 0);
lean_inc(v_val_1307_);
lean_dec_ref_known(v_isLinearInst_x3f_1306_, 1);
if (v_isShared_1305_ == 0)
{
lean_ctor_set(v___x_1304_, 0, v_val_1307_);
v___x_1309_ = v___x_1304_;
goto v_reusejp_1308_;
}
else
{
lean_object* v_reuseFailAlloc_1310_; 
v_reuseFailAlloc_1310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1310_, 0, v_val_1307_);
v___x_1309_ = v_reuseFailAlloc_1310_;
goto v_reusejp_1308_;
}
v_reusejp_1308_:
{
return v___x_1309_;
}
}
else
{
lean_object* v___x_1311_; lean_object* v___x_1312_; 
lean_dec(v_isLinearInst_x3f_1306_);
lean_del_object(v___x_1304_);
v___x_1311_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1);
v___x_1312_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1311_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_);
return v___x_1312_;
}
}
}
else
{
lean_object* v_a_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1321_; 
v_a_1314_ = lean_ctor_get(v___x_1301_, 0);
v_isSharedCheck_1321_ = !lean_is_exclusive(v___x_1301_);
if (v_isSharedCheck_1321_ == 0)
{
v___x_1316_ = v___x_1301_;
v_isShared_1317_ = v_isSharedCheck_1321_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_a_1314_);
lean_dec(v___x_1301_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1321_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v___x_1319_; 
if (v_isShared_1317_ == 0)
{
v___x_1319_ = v___x_1316_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v_a_1314_);
v___x_1319_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
return v___x_1319_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___boxed(lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_){
_start:
{
lean_object* v_res_1334_; 
v_res_1334_ = l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst(v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_);
lean_dec(v_a_1332_);
lean_dec_ref(v_a_1331_);
lean_dec(v_a_1330_);
lean_dec_ref(v_a_1329_);
lean_dec(v_a_1328_);
lean_dec_ref(v_a_1327_);
lean_dec(v_a_1326_);
lean_dec_ref(v_a_1325_);
lean_dec(v_a_1324_);
lean_dec(v_a_1323_);
lean_dec(v_a_1322_);
return v_res_1334_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1(void){
_start:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; 
v___x_1336_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__0));
v___x_1337_ = l_Lean_stringToMessageData(v___x_1336_);
return v___x_1337_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getRingInst(lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_){
_start:
{
lean_object* v___x_1350_; 
v___x_1350_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_);
if (lean_ptr_tag(v___x_1350_) == 0)
{
lean_object* v_a_1351_; lean_object* v___x_1353_; uint8_t v_isShared_1354_; uint8_t v_isSharedCheck_1362_; 
v_a_1351_ = lean_ctor_get(v___x_1350_, 0);
v_isSharedCheck_1362_ = !lean_is_exclusive(v___x_1350_);
if (v_isSharedCheck_1362_ == 0)
{
v___x_1353_ = v___x_1350_;
v_isShared_1354_ = v_isSharedCheck_1362_;
goto v_resetjp_1352_;
}
else
{
lean_inc(v_a_1351_);
lean_dec(v___x_1350_);
v___x_1353_ = lean_box(0);
v_isShared_1354_ = v_isSharedCheck_1362_;
goto v_resetjp_1352_;
}
v_resetjp_1352_:
{
lean_object* v_ringInst_x3f_1355_; 
v_ringInst_x3f_1355_ = lean_ctor_get(v_a_1351_, 12);
lean_inc(v_ringInst_x3f_1355_);
lean_dec(v_a_1351_);
if (lean_obj_tag(v_ringInst_x3f_1355_) == 1)
{
lean_object* v_val_1356_; lean_object* v___x_1358_; 
v_val_1356_ = lean_ctor_get(v_ringInst_x3f_1355_, 0);
lean_inc(v_val_1356_);
lean_dec_ref_known(v_ringInst_x3f_1355_, 1);
if (v_isShared_1354_ == 0)
{
lean_ctor_set(v___x_1353_, 0, v_val_1356_);
v___x_1358_ = v___x_1353_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1359_; 
v_reuseFailAlloc_1359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1359_, 0, v_val_1356_);
v___x_1358_ = v_reuseFailAlloc_1359_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
return v___x_1358_;
}
}
else
{
lean_object* v___x_1360_; lean_object* v___x_1361_; 
lean_dec(v_ringInst_x3f_1355_);
lean_del_object(v___x_1353_);
v___x_1360_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1);
v___x_1361_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1360_, v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_);
return v___x_1361_;
}
}
}
else
{
lean_object* v_a_1363_; lean_object* v___x_1365_; uint8_t v_isShared_1366_; uint8_t v_isSharedCheck_1370_; 
v_a_1363_ = lean_ctor_get(v___x_1350_, 0);
v_isSharedCheck_1370_ = !lean_is_exclusive(v___x_1350_);
if (v_isSharedCheck_1370_ == 0)
{
v___x_1365_ = v___x_1350_;
v_isShared_1366_ = v_isSharedCheck_1370_;
goto v_resetjp_1364_;
}
else
{
lean_inc(v_a_1363_);
lean_dec(v___x_1350_);
v___x_1365_ = lean_box(0);
v_isShared_1366_ = v_isSharedCheck_1370_;
goto v_resetjp_1364_;
}
v_resetjp_1364_:
{
lean_object* v___x_1368_; 
if (v_isShared_1366_ == 0)
{
v___x_1368_ = v___x_1365_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1369_; 
v_reuseFailAlloc_1369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1369_, 0, v_a_1363_);
v___x_1368_ = v_reuseFailAlloc_1369_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
return v___x_1368_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getRingInst___boxed(lean_object* v_a_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_, lean_object* v_a_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_){
_start:
{
lean_object* v_res_1383_; 
v_res_1383_ = l_Lean_Meta_Grind_Arith_Linear_getRingInst(v_a_1371_, v_a_1372_, v_a_1373_, v_a_1374_, v_a_1375_, v_a_1376_, v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_);
lean_dec(v_a_1381_);
lean_dec_ref(v_a_1380_);
lean_dec(v_a_1379_);
lean_dec_ref(v_a_1378_);
lean_dec(v_a_1377_);
lean_dec_ref(v_a_1376_);
lean_dec(v_a_1375_);
lean_dec_ref(v_a_1374_);
lean_dec(v_a_1373_);
lean_dec(v_a_1372_);
lean_dec(v_a_1371_);
return v_res_1383_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1(void){
_start:
{
lean_object* v___x_1385_; lean_object* v___x_1386_; 
v___x_1385_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__0));
v___x_1386_ = l_Lean_stringToMessageData(v___x_1385_);
return v___x_1386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getCommRingInst(lean_object* v_a_1387_, lean_object* v_a_1388_, lean_object* v_a_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_){
_start:
{
lean_object* v___x_1399_; 
v___x_1399_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1387_, v_a_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_, v_a_1394_, v_a_1395_, v_a_1396_, v_a_1397_);
if (lean_ptr_tag(v___x_1399_) == 0)
{
lean_object* v_a_1400_; lean_object* v___x_1402_; uint8_t v_isShared_1403_; uint8_t v_isSharedCheck_1411_; 
v_a_1400_ = lean_ctor_get(v___x_1399_, 0);
v_isSharedCheck_1411_ = !lean_is_exclusive(v___x_1399_);
if (v_isSharedCheck_1411_ == 0)
{
v___x_1402_ = v___x_1399_;
v_isShared_1403_ = v_isSharedCheck_1411_;
goto v_resetjp_1401_;
}
else
{
lean_inc(v_a_1400_);
lean_dec(v___x_1399_);
v___x_1402_ = lean_box(0);
v_isShared_1403_ = v_isSharedCheck_1411_;
goto v_resetjp_1401_;
}
v_resetjp_1401_:
{
lean_object* v_commRingInst_x3f_1404_; 
v_commRingInst_x3f_1404_ = lean_ctor_get(v_a_1400_, 13);
lean_inc(v_commRingInst_x3f_1404_);
lean_dec(v_a_1400_);
if (lean_obj_tag(v_commRingInst_x3f_1404_) == 1)
{
lean_object* v_val_1405_; lean_object* v___x_1407_; 
v_val_1405_ = lean_ctor_get(v_commRingInst_x3f_1404_, 0);
lean_inc(v_val_1405_);
lean_dec_ref_known(v_commRingInst_x3f_1404_, 1);
if (v_isShared_1403_ == 0)
{
lean_ctor_set(v___x_1402_, 0, v_val_1405_);
v___x_1407_ = v___x_1402_;
goto v_reusejp_1406_;
}
else
{
lean_object* v_reuseFailAlloc_1408_; 
v_reuseFailAlloc_1408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1408_, 0, v_val_1405_);
v___x_1407_ = v_reuseFailAlloc_1408_;
goto v_reusejp_1406_;
}
v_reusejp_1406_:
{
return v___x_1407_;
}
}
else
{
lean_object* v___x_1409_; lean_object* v___x_1410_; 
lean_dec(v_commRingInst_x3f_1404_);
lean_del_object(v___x_1402_);
v___x_1409_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1);
v___x_1410_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1409_, v_a_1394_, v_a_1395_, v_a_1396_, v_a_1397_);
return v___x_1410_;
}
}
}
else
{
lean_object* v_a_1412_; lean_object* v___x_1414_; uint8_t v_isShared_1415_; uint8_t v_isSharedCheck_1419_; 
v_a_1412_ = lean_ctor_get(v___x_1399_, 0);
v_isSharedCheck_1419_ = !lean_is_exclusive(v___x_1399_);
if (v_isSharedCheck_1419_ == 0)
{
v___x_1414_ = v___x_1399_;
v_isShared_1415_ = v_isSharedCheck_1419_;
goto v_resetjp_1413_;
}
else
{
lean_inc(v_a_1412_);
lean_dec(v___x_1399_);
v___x_1414_ = lean_box(0);
v_isShared_1415_ = v_isSharedCheck_1419_;
goto v_resetjp_1413_;
}
v_resetjp_1413_:
{
lean_object* v___x_1417_; 
if (v_isShared_1415_ == 0)
{
v___x_1417_ = v___x_1414_;
goto v_reusejp_1416_;
}
else
{
lean_object* v_reuseFailAlloc_1418_; 
v_reuseFailAlloc_1418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1418_, 0, v_a_1412_);
v___x_1417_ = v_reuseFailAlloc_1418_;
goto v_reusejp_1416_;
}
v_reusejp_1416_:
{
return v___x_1417_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___boxed(lean_object* v_a_1420_, lean_object* v_a_1421_, lean_object* v_a_1422_, lean_object* v_a_1423_, lean_object* v_a_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_){
_start:
{
lean_object* v_res_1432_; 
v_res_1432_ = l_Lean_Meta_Grind_Arith_Linear_getCommRingInst(v_a_1420_, v_a_1421_, v_a_1422_, v_a_1423_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_, v_a_1428_, v_a_1429_, v_a_1430_);
lean_dec(v_a_1430_);
lean_dec_ref(v_a_1429_);
lean_dec(v_a_1428_);
lean_dec_ref(v_a_1427_);
lean_dec(v_a_1426_);
lean_dec_ref(v_a_1425_);
lean_dec(v_a_1424_);
lean_dec_ref(v_a_1423_);
lean_dec(v_a_1422_);
lean_dec(v_a_1421_);
lean_dec(v_a_1420_);
return v_res_1432_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1(void){
_start:
{
lean_object* v___x_1434_; lean_object* v___x_1435_; 
v___x_1434_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__0));
v___x_1435_ = l_Lean_stringToMessageData(v___x_1434_);
return v___x_1435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst(lean_object* v_a_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_, lean_object* v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_){
_start:
{
lean_object* v___x_1448_; 
v___x_1448_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1436_, v_a_1437_, v_a_1438_, v_a_1439_, v_a_1440_, v_a_1441_, v_a_1442_, v_a_1443_, v_a_1444_, v_a_1445_, v_a_1446_);
if (lean_ptr_tag(v___x_1448_) == 0)
{
lean_object* v_a_1449_; lean_object* v___x_1451_; uint8_t v_isShared_1452_; uint8_t v_isSharedCheck_1460_; 
v_a_1449_ = lean_ctor_get(v___x_1448_, 0);
v_isSharedCheck_1460_ = !lean_is_exclusive(v___x_1448_);
if (v_isSharedCheck_1460_ == 0)
{
v___x_1451_ = v___x_1448_;
v_isShared_1452_ = v_isSharedCheck_1460_;
goto v_resetjp_1450_;
}
else
{
lean_inc(v_a_1449_);
lean_dec(v___x_1448_);
v___x_1451_ = lean_box(0);
v_isShared_1452_ = v_isSharedCheck_1460_;
goto v_resetjp_1450_;
}
v_resetjp_1450_:
{
lean_object* v_orderedRingInst_x3f_1453_; 
v_orderedRingInst_x3f_1453_ = lean_ctor_get(v_a_1449_, 14);
lean_inc(v_orderedRingInst_x3f_1453_);
lean_dec(v_a_1449_);
if (lean_obj_tag(v_orderedRingInst_x3f_1453_) == 1)
{
lean_object* v_val_1454_; lean_object* v___x_1456_; 
v_val_1454_ = lean_ctor_get(v_orderedRingInst_x3f_1453_, 0);
lean_inc(v_val_1454_);
lean_dec_ref_known(v_orderedRingInst_x3f_1453_, 1);
if (v_isShared_1452_ == 0)
{
lean_ctor_set(v___x_1451_, 0, v_val_1454_);
v___x_1456_ = v___x_1451_;
goto v_reusejp_1455_;
}
else
{
lean_object* v_reuseFailAlloc_1457_; 
v_reuseFailAlloc_1457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1457_, 0, v_val_1454_);
v___x_1456_ = v_reuseFailAlloc_1457_;
goto v_reusejp_1455_;
}
v_reusejp_1455_:
{
return v___x_1456_;
}
}
else
{
lean_object* v___x_1458_; lean_object* v___x_1459_; 
lean_dec(v_orderedRingInst_x3f_1453_);
lean_del_object(v___x_1451_);
v___x_1458_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1);
v___x_1459_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1458_, v_a_1443_, v_a_1444_, v_a_1445_, v_a_1446_);
return v___x_1459_;
}
}
}
else
{
lean_object* v_a_1461_; lean_object* v___x_1463_; uint8_t v_isShared_1464_; uint8_t v_isSharedCheck_1468_; 
v_a_1461_ = lean_ctor_get(v___x_1448_, 0);
v_isSharedCheck_1468_ = !lean_is_exclusive(v___x_1448_);
if (v_isSharedCheck_1468_ == 0)
{
v___x_1463_ = v___x_1448_;
v_isShared_1464_ = v_isSharedCheck_1468_;
goto v_resetjp_1462_;
}
else
{
lean_inc(v_a_1461_);
lean_dec(v___x_1448_);
v___x_1463_ = lean_box(0);
v_isShared_1464_ = v_isSharedCheck_1468_;
goto v_resetjp_1462_;
}
v_resetjp_1462_:
{
lean_object* v___x_1466_; 
if (v_isShared_1464_ == 0)
{
v___x_1466_ = v___x_1463_;
goto v_reusejp_1465_;
}
else
{
lean_object* v_reuseFailAlloc_1467_; 
v_reuseFailAlloc_1467_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1467_, 0, v_a_1461_);
v___x_1466_ = v_reuseFailAlloc_1467_;
goto v_reusejp_1465_;
}
v_reusejp_1465_:
{
return v___x_1466_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___boxed(lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_, lean_object* v_a_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_){
_start:
{
lean_object* v_res_1481_; 
v_res_1481_ = l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst(v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_, v_a_1474_, v_a_1475_, v_a_1476_, v_a_1477_, v_a_1478_, v_a_1479_);
lean_dec(v_a_1479_);
lean_dec_ref(v_a_1478_);
lean_dec(v_a_1477_);
lean_dec_ref(v_a_1476_);
lean_dec(v_a_1475_);
lean_dec_ref(v_a_1474_);
lean_dec(v_a_1473_);
lean_dec_ref(v_a_1472_);
lean_dec(v_a_1471_);
lean_dec(v_a_1470_);
lean_dec(v_a_1469_);
return v_res_1481_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go_spec__0(lean_object* v_a_1482_){
_start:
{
lean_object* v___x_1483_; 
v___x_1483_ = l_Rat_ofInt(v_a_1482_);
return v___x_1483_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go(lean_object* v_a_1484_, lean_object* v_v_1485_, lean_object* v_a_1486_){
_start:
{
if (!lean_is_scalar(v_a_1486_))
{
lean_object* v_k_1488_; lean_object* v_v_1489_; lean_object* v_p_1490_; lean_object* v_size_1491_; uint8_t v___x_1492_; 
v_k_1488_ = lean_ctor_get(v_a_1486_, 0);
lean_inc(v_k_1488_);
v_v_1489_ = lean_ctor_get(v_a_1486_, 1);
lean_inc(v_v_1489_);
v_p_1490_ = lean_ctor_get(v_a_1486_, 2);
lean_inc(v_p_1490_);
lean_dec_ref_known(v_a_1486_, 3);
v_size_1491_ = lean_ctor_get(v_a_1484_, 2);
v___x_1492_ = lean_nat_dec_lt(v_v_1489_, v_size_1491_);
if (v___x_1492_ == 0)
{
lean_object* v___x_1493_; 
lean_dec(v_p_1490_);
lean_dec(v_v_1489_);
lean_dec(v_k_1488_);
lean_dec_ref(v_v_1485_);
v___x_1493_ = lean_box(0);
return v___x_1493_;
}
else
{
lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; 
v___x_1494_ = l_instInhabitedRat;
v___x_1495_ = l_Rat_ofInt(v_k_1488_);
v___x_1496_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1494_, v_a_1484_, v_v_1489_);
lean_dec(v_v_1489_);
v___x_1497_ = l_Rat_mul(v___x_1495_, v___x_1496_);
lean_dec_ref(v___x_1495_);
v___x_1498_ = l_Rat_add(v_v_1485_, v___x_1497_);
v_v_1485_ = v___x_1498_;
v_a_1486_ = v_p_1490_;
goto _start;
}
}
else
{
lean_object* v___x_1487_; 
v___x_1487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1487_, 0, v_v_1485_);
return v___x_1487_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go___boxed(lean_object* v_a_1500_, lean_object* v_v_1501_, lean_object* v_a_1502_){
_start:
{
lean_object* v_res_1503_; 
v_res_1503_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go(v_a_1500_, v_v_1501_, v_a_1502_);
lean_dec_ref(v_a_1500_);
return v_res_1503_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_Linarith_Poly_eval_x3f_spec__0(lean_object* v_a_1504_){
_start:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; 
v___x_1505_ = lean_nat_to_int(v_a_1504_);
v___x_1506_ = l_Rat_ofInt(v___x_1505_);
return v___x_1506_;
}
}
static lean_object* _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0(void){
_start:
{
lean_object* v___x_1507_; lean_object* v___x_1508_; 
v___x_1507_ = lean_unsigned_to_nat(0u);
v___x_1508_ = l_Nat_cast___at___00Lean_Grind_Linarith_Poly_eval_x3f_spec__0(v___x_1507_);
return v___x_1508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_eval_x3f(lean_object* v_p_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_){
_start:
{
lean_object* v___x_1522_; 
v___x_1522_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1510_, v_a_1511_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_, v_a_1516_, v_a_1517_, v_a_1518_, v_a_1519_, v_a_1520_);
if (lean_ptr_tag(v___x_1522_) == 0)
{
lean_object* v_a_1523_; lean_object* v___x_1525_; uint8_t v_isShared_1526_; uint8_t v_isSharedCheck_1533_; 
v_a_1523_ = lean_ctor_get(v___x_1522_, 0);
v_isSharedCheck_1533_ = !lean_is_exclusive(v___x_1522_);
if (v_isSharedCheck_1533_ == 0)
{
v___x_1525_ = v___x_1522_;
v_isShared_1526_ = v_isSharedCheck_1533_;
goto v_resetjp_1524_;
}
else
{
lean_inc(v_a_1523_);
lean_dec(v___x_1522_);
v___x_1525_ = lean_box(0);
v_isShared_1526_ = v_isSharedCheck_1533_;
goto v_resetjp_1524_;
}
v_resetjp_1524_:
{
lean_object* v_assignment_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1531_; 
v_assignment_1527_ = lean_ctor_get(v_a_1523_, 35);
lean_inc_ref(v_assignment_1527_);
lean_dec(v_a_1523_);
v___x_1528_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0, &l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0_once, _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0);
v___x_1529_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go(v_assignment_1527_, v___x_1528_, v_p_1509_);
lean_dec_ref(v_assignment_1527_);
if (v_isShared_1526_ == 0)
{
lean_ctor_set(v___x_1525_, 0, v___x_1529_);
v___x_1531_ = v___x_1525_;
goto v_reusejp_1530_;
}
else
{
lean_object* v_reuseFailAlloc_1532_; 
v_reuseFailAlloc_1532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1532_, 0, v___x_1529_);
v___x_1531_ = v_reuseFailAlloc_1532_;
goto v_reusejp_1530_;
}
v_reusejp_1530_:
{
return v___x_1531_;
}
}
}
else
{
lean_object* v_a_1534_; lean_object* v___x_1536_; uint8_t v_isShared_1537_; uint8_t v_isSharedCheck_1541_; 
lean_dec(v_p_1509_);
v_a_1534_ = lean_ctor_get(v___x_1522_, 0);
v_isSharedCheck_1541_ = !lean_is_exclusive(v___x_1522_);
if (v_isSharedCheck_1541_ == 0)
{
v___x_1536_ = v___x_1522_;
v_isShared_1537_ = v_isSharedCheck_1541_;
goto v_resetjp_1535_;
}
else
{
lean_inc(v_a_1534_);
lean_dec(v___x_1522_);
v___x_1536_ = lean_box(0);
v_isShared_1537_ = v_isSharedCheck_1541_;
goto v_resetjp_1535_;
}
v_resetjp_1535_:
{
lean_object* v___x_1539_; 
if (v_isShared_1537_ == 0)
{
v___x_1539_ = v___x_1536_;
goto v_reusejp_1538_;
}
else
{
lean_object* v_reuseFailAlloc_1540_; 
v_reuseFailAlloc_1540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1540_, 0, v_a_1534_);
v___x_1539_ = v_reuseFailAlloc_1540_;
goto v_reusejp_1538_;
}
v_reusejp_1538_:
{
return v___x_1539_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_eval_x3f___boxed(lean_object* v_p_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_, lean_object* v_a_1549_, lean_object* v_a_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_){
_start:
{
lean_object* v_res_1555_; 
v_res_1555_ = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1542_, v_a_1543_, v_a_1544_, v_a_1545_, v_a_1546_, v_a_1547_, v_a_1548_, v_a_1549_, v_a_1550_, v_a_1551_, v_a_1552_, v_a_1553_);
lean_dec(v_a_1553_);
lean_dec_ref(v_a_1552_);
lean_dec(v_a_1551_);
lean_dec_ref(v_a_1550_);
lean_dec(v_a_1549_);
lean_dec_ref(v_a_1548_);
lean_dec(v_a_1547_);
lean_dec_ref(v_a_1546_);
lean_dec(v_a_1545_);
lean_dec(v_a_1544_);
lean_dec(v_a_1543_);
return v_res_1555_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Nat_cast___at___00Lean_Grind_Linarith_Poly_eval_x3f_spec__0_spec__0(lean_object* v_a_1556_){
_start:
{
lean_object* v___x_1557_; 
v___x_1557_ = lean_nat_to_int(v_a_1556_);
return v___x_1557_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied(lean_object* v_c_1558_, lean_object* v_a_1559_, lean_object* v_a_1560_, lean_object* v_a_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_){
_start:
{
lean_object* v_p_1571_; uint8_t v_strict_1572_; lean_object* v___x_1573_; 
v_p_1571_ = lean_ctor_get(v_c_1558_, 0);
lean_inc(v_p_1571_);
v_strict_1572_ = lean_ctor_get_uint8(v_c_1558_, sizeof(void*)*2);
lean_dec_ref(v_c_1558_);
v___x_1573_ = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1571_, v_a_1559_, v_a_1560_, v_a_1561_, v_a_1562_, v_a_1563_, v_a_1564_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_, v_a_1569_);
if (lean_ptr_tag(v___x_1573_) == 0)
{
lean_object* v_a_1574_; lean_object* v___x_1576_; uint8_t v_isShared_1577_; uint8_t v_isSharedCheck_1599_; 
v_a_1574_ = lean_ctor_get(v___x_1573_, 0);
v_isSharedCheck_1599_ = !lean_is_exclusive(v___x_1573_);
if (v_isSharedCheck_1599_ == 0)
{
v___x_1576_ = v___x_1573_;
v_isShared_1577_ = v_isSharedCheck_1599_;
goto v_resetjp_1575_;
}
else
{
lean_inc(v_a_1574_);
lean_dec(v___x_1573_);
v___x_1576_ = lean_box(0);
v_isShared_1577_ = v_isSharedCheck_1599_;
goto v_resetjp_1575_;
}
v_resetjp_1575_:
{
if (lean_obj_tag(v_a_1574_) == 1)
{
if (v_strict_1572_ == 0)
{
lean_object* v_val_1578_; lean_object* v___x_1579_; uint8_t v___x_1580_; uint8_t v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1584_; 
v_val_1578_ = lean_ctor_get(v_a_1574_, 0);
lean_inc(v_val_1578_);
lean_dec_ref_known(v_a_1574_, 1);
v___x_1579_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0, &l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0_once, _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0);
v___x_1580_ = l_Rat_instDecidableLe(v_val_1578_, v___x_1579_);
v___x_1581_ = l_Lean_Bool_toLBool(v___x_1580_);
v___x_1582_ = lean_box(v___x_1581_);
if (v_isShared_1577_ == 0)
{
lean_ctor_set(v___x_1576_, 0, v___x_1582_);
v___x_1584_ = v___x_1576_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v___x_1582_);
v___x_1584_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
return v___x_1584_;
}
}
else
{
lean_object* v_val_1586_; lean_object* v___x_1587_; uint8_t v___x_1588_; uint8_t v___x_1589_; lean_object* v___x_1590_; lean_object* v___x_1592_; 
v_val_1586_ = lean_ctor_get(v_a_1574_, 0);
lean_inc(v_val_1586_);
lean_dec_ref_known(v_a_1574_, 1);
v___x_1587_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0, &l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0_once, _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0);
v___x_1588_ = l_Rat_blt(v_val_1586_, v___x_1587_);
v___x_1589_ = l_Lean_Bool_toLBool(v___x_1588_);
v___x_1590_ = lean_box(v___x_1589_);
if (v_isShared_1577_ == 0)
{
lean_ctor_set(v___x_1576_, 0, v___x_1590_);
v___x_1592_ = v___x_1576_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v___x_1590_);
v___x_1592_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
return v___x_1592_;
}
}
}
else
{
uint8_t v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1597_; 
lean_dec(v_a_1574_);
v___x_1594_ = 2;
v___x_1595_ = lean_box(v___x_1594_);
if (v_isShared_1577_ == 0)
{
lean_ctor_set(v___x_1576_, 0, v___x_1595_);
v___x_1597_ = v___x_1576_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v___x_1595_);
v___x_1597_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
return v___x_1597_;
}
}
}
}
else
{
lean_object* v_a_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1607_; 
v_a_1600_ = lean_ctor_get(v___x_1573_, 0);
v_isSharedCheck_1607_ = !lean_is_exclusive(v___x_1573_);
if (v_isSharedCheck_1607_ == 0)
{
v___x_1602_ = v___x_1573_;
v_isShared_1603_ = v_isSharedCheck_1607_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_a_1600_);
lean_dec(v___x_1573_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1607_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v___x_1605_; 
if (v_isShared_1603_ == 0)
{
v___x_1605_ = v___x_1602_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v_a_1600_);
v___x_1605_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1604_;
}
v_reusejp_1604_:
{
return v___x_1605_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied___boxed(lean_object* v_c_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_){
_start:
{
lean_object* v_res_1621_; 
v_res_1621_ = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied(v_c_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_);
lean_dec(v_a_1619_);
lean_dec_ref(v_a_1618_);
lean_dec(v_a_1617_);
lean_dec_ref(v_a_1616_);
lean_dec(v_a_1615_);
lean_dec_ref(v_a_1614_);
lean_dec(v_a_1613_);
lean_dec_ref(v_a_1612_);
lean_dec(v_a_1611_);
lean_dec(v_a_1610_);
lean_dec(v_a_1609_);
return v_res_1621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied(lean_object* v_c_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_, lean_object* v_a_1633_){
_start:
{
lean_object* v_p_1635_; lean_object* v___x_1636_; 
v_p_1635_ = lean_ctor_get(v_c_1622_, 0);
lean_inc(v_p_1635_);
lean_dec_ref(v_c_1622_);
v___x_1636_ = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1635_, v_a_1623_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_, v_a_1630_, v_a_1631_, v_a_1632_, v_a_1633_);
if (lean_ptr_tag(v___x_1636_) == 0)
{
lean_object* v_a_1637_; lean_object* v___x_1639_; uint8_t v_isShared_1640_; uint8_t v_isSharedCheck_1656_; 
v_a_1637_ = lean_ctor_get(v___x_1636_, 0);
v_isSharedCheck_1656_ = !lean_is_exclusive(v___x_1636_);
if (v_isSharedCheck_1656_ == 0)
{
v___x_1639_ = v___x_1636_;
v_isShared_1640_ = v_isSharedCheck_1656_;
goto v_resetjp_1638_;
}
else
{
lean_inc(v_a_1637_);
lean_dec(v___x_1636_);
v___x_1639_ = lean_box(0);
v_isShared_1640_ = v_isSharedCheck_1656_;
goto v_resetjp_1638_;
}
v_resetjp_1638_:
{
uint8_t v___y_1642_; 
if (lean_obj_tag(v_a_1637_) == 1)
{
lean_object* v_val_1648_; lean_object* v___x_1649_; uint8_t v___x_1650_; 
v_val_1648_ = lean_ctor_get(v_a_1637_, 0);
lean_inc(v_val_1648_);
lean_dec_ref_known(v_a_1637_, 1);
v___x_1649_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0, &l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0_once, _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0);
v___x_1650_ = l_instDecidableEqRat_decEq(v_val_1648_, v___x_1649_);
lean_dec(v_val_1648_);
if (v___x_1650_ == 0)
{
uint8_t v___x_1651_; 
v___x_1651_ = 1;
v___y_1642_ = v___x_1651_;
goto v___jp_1641_;
}
else
{
uint8_t v___x_1652_; 
v___x_1652_ = 0;
v___y_1642_ = v___x_1652_;
goto v___jp_1641_;
}
}
else
{
uint8_t v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; 
lean_del_object(v___x_1639_);
lean_dec(v_a_1637_);
v___x_1653_ = 2;
v___x_1654_ = lean_box(v___x_1653_);
v___x_1655_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1654_);
return v___x_1655_;
}
v___jp_1641_:
{
uint8_t v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1646_; 
v___x_1643_ = l_Lean_Bool_toLBool(v___y_1642_);
v___x_1644_ = lean_box(v___x_1643_);
if (v_isShared_1640_ == 0)
{
lean_ctor_set(v___x_1639_, 0, v___x_1644_);
v___x_1646_ = v___x_1639_;
goto v_reusejp_1645_;
}
else
{
lean_object* v_reuseFailAlloc_1647_; 
v_reuseFailAlloc_1647_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1647_, 0, v___x_1644_);
v___x_1646_ = v_reuseFailAlloc_1647_;
goto v_reusejp_1645_;
}
v_reusejp_1645_:
{
return v___x_1646_;
}
}
}
}
else
{
lean_object* v_a_1657_; lean_object* v___x_1659_; uint8_t v_isShared_1660_; uint8_t v_isSharedCheck_1664_; 
v_a_1657_ = lean_ctor_get(v___x_1636_, 0);
v_isSharedCheck_1664_ = !lean_is_exclusive(v___x_1636_);
if (v_isSharedCheck_1664_ == 0)
{
v___x_1659_ = v___x_1636_;
v_isShared_1660_ = v_isSharedCheck_1664_;
goto v_resetjp_1658_;
}
else
{
lean_inc(v_a_1657_);
lean_dec(v___x_1636_);
v___x_1659_ = lean_box(0);
v_isShared_1660_ = v_isSharedCheck_1664_;
goto v_resetjp_1658_;
}
v_resetjp_1658_:
{
lean_object* v___x_1662_; 
if (v_isShared_1660_ == 0)
{
v___x_1662_ = v___x_1659_;
goto v_reusejp_1661_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v_a_1657_);
v___x_1662_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1661_;
}
v_reusejp_1661_:
{
return v___x_1662_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied___boxed(lean_object* v_c_1665_, lean_object* v_a_1666_, lean_object* v_a_1667_, lean_object* v_a_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_, lean_object* v_a_1677_){
_start:
{
lean_object* v_res_1678_; 
v_res_1678_ = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied(v_c_1665_, v_a_1666_, v_a_1667_, v_a_1668_, v_a_1669_, v_a_1670_, v_a_1671_, v_a_1672_, v_a_1673_, v_a_1674_, v_a_1675_, v_a_1676_);
lean_dec(v_a_1676_);
lean_dec_ref(v_a_1675_);
lean_dec(v_a_1674_);
lean_dec_ref(v_a_1673_);
lean_dec(v_a_1672_);
lean_dec_ref(v_a_1671_);
lean_dec(v_a_1670_);
lean_dec_ref(v_a_1669_);
lean_dec(v_a_1668_);
lean_dec(v_a_1667_);
lean_dec(v_a_1666_);
return v_res_1678_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0(lean_object* v_a_1679_, lean_object* v_x_1680_, lean_object* v_s_1681_){
_start:
{
lean_object* v_structs_1682_; lean_object* v_typeIdOf_1683_; lean_object* v_exprToStructId_1684_; lean_object* v_exprToStructIdEntries_1685_; lean_object* v_forbiddenNatModules_1686_; lean_object* v_natStructs_1687_; lean_object* v_natTypeIdOf_1688_; lean_object* v_exprToNatStructId_1689_; lean_object* v___x_1690_; uint8_t v___x_1691_; 
v_structs_1682_ = lean_ctor_get(v_s_1681_, 0);
v_typeIdOf_1683_ = lean_ctor_get(v_s_1681_, 1);
v_exprToStructId_1684_ = lean_ctor_get(v_s_1681_, 2);
v_exprToStructIdEntries_1685_ = lean_ctor_get(v_s_1681_, 3);
v_forbiddenNatModules_1686_ = lean_ctor_get(v_s_1681_, 4);
v_natStructs_1687_ = lean_ctor_get(v_s_1681_, 5);
v_natTypeIdOf_1688_ = lean_ctor_get(v_s_1681_, 6);
v_exprToNatStructId_1689_ = lean_ctor_get(v_s_1681_, 7);
v___x_1690_ = lean_array_get_size(v_structs_1682_);
v___x_1691_ = lean_nat_dec_lt(v_a_1679_, v___x_1690_);
if (v___x_1691_ == 0)
{
return v_s_1681_;
}
else
{
lean_object* v___x_1693_; uint8_t v_isShared_1694_; uint8_t v_isSharedCheck_1753_; 
lean_inc_ref(v_exprToNatStructId_1689_);
lean_inc_ref(v_natTypeIdOf_1688_);
lean_inc_ref(v_natStructs_1687_);
lean_inc_ref(v_forbiddenNatModules_1686_);
lean_inc_ref(v_exprToStructIdEntries_1685_);
lean_inc_ref(v_exprToStructId_1684_);
lean_inc_ref(v_typeIdOf_1683_);
lean_inc_ref(v_structs_1682_);
v_isSharedCheck_1753_ = !lean_is_exclusive(v_s_1681_);
if (v_isSharedCheck_1753_ == 0)
{
lean_object* v_unused_1754_; lean_object* v_unused_1755_; lean_object* v_unused_1756_; lean_object* v_unused_1757_; lean_object* v_unused_1758_; lean_object* v_unused_1759_; lean_object* v_unused_1760_; lean_object* v_unused_1761_; 
v_unused_1754_ = lean_ctor_get(v_s_1681_, 7);
lean_dec(v_unused_1754_);
v_unused_1755_ = lean_ctor_get(v_s_1681_, 6);
lean_dec(v_unused_1755_);
v_unused_1756_ = lean_ctor_get(v_s_1681_, 5);
lean_dec(v_unused_1756_);
v_unused_1757_ = lean_ctor_get(v_s_1681_, 4);
lean_dec(v_unused_1757_);
v_unused_1758_ = lean_ctor_get(v_s_1681_, 3);
lean_dec(v_unused_1758_);
v_unused_1759_ = lean_ctor_get(v_s_1681_, 2);
lean_dec(v_unused_1759_);
v_unused_1760_ = lean_ctor_get(v_s_1681_, 1);
lean_dec(v_unused_1760_);
v_unused_1761_ = lean_ctor_get(v_s_1681_, 0);
lean_dec(v_unused_1761_);
v___x_1693_ = v_s_1681_;
v_isShared_1694_ = v_isSharedCheck_1753_;
goto v_resetjp_1692_;
}
else
{
lean_dec(v_s_1681_);
v___x_1693_ = lean_box(0);
v_isShared_1694_ = v_isSharedCheck_1753_;
goto v_resetjp_1692_;
}
v_resetjp_1692_:
{
lean_object* v_v_1695_; lean_object* v_id_1696_; lean_object* v_ringId_x3f_1697_; lean_object* v_type_1698_; lean_object* v_u_1699_; lean_object* v_intModuleInst_1700_; lean_object* v_leInst_x3f_1701_; lean_object* v_ltInst_x3f_1702_; lean_object* v_lawfulOrderLTInst_x3f_1703_; lean_object* v_isPreorderInst_x3f_1704_; lean_object* v_orderedAddInst_x3f_1705_; lean_object* v_isLinearInst_x3f_1706_; lean_object* v_noNatDivInst_x3f_1707_; lean_object* v_ringInst_x3f_1708_; lean_object* v_commRingInst_x3f_1709_; lean_object* v_orderedRingInst_x3f_1710_; lean_object* v_fieldInst_x3f_1711_; lean_object* v_charInst_x3f_1712_; lean_object* v_zero_1713_; lean_object* v_ofNatZero_1714_; lean_object* v_one_x3f_1715_; lean_object* v_leFn_x3f_1716_; lean_object* v_ltFn_x3f_1717_; lean_object* v_addFn_1718_; lean_object* v_zsmulFn_1719_; lean_object* v_nsmulFn_1720_; lean_object* v_zsmulFn_x3f_1721_; lean_object* v_nsmulFn_x3f_1722_; lean_object* v_homomulFn_x3f_1723_; lean_object* v_subFn_1724_; lean_object* v_negFn_1725_; lean_object* v_vars_1726_; lean_object* v_varMap_1727_; lean_object* v_lowers_1728_; lean_object* v_uppers_1729_; lean_object* v_diseqs_1730_; lean_object* v_assignment_1731_; uint8_t v_caseSplits_1732_; lean_object* v_conflict_x3f_1733_; lean_object* v_diseqSplits_1734_; lean_object* v_elimEqs_1735_; lean_object* v_elimStack_1736_; lean_object* v_occurs_1737_; lean_object* v_ignored_1738_; lean_object* v___x_1740_; uint8_t v_isShared_1741_; uint8_t v_isSharedCheck_1752_; 
v_v_1695_ = lean_array_fget(v_structs_1682_, v_a_1679_);
v_id_1696_ = lean_ctor_get(v_v_1695_, 0);
v_ringId_x3f_1697_ = lean_ctor_get(v_v_1695_, 1);
v_type_1698_ = lean_ctor_get(v_v_1695_, 2);
v_u_1699_ = lean_ctor_get(v_v_1695_, 3);
v_intModuleInst_1700_ = lean_ctor_get(v_v_1695_, 4);
v_leInst_x3f_1701_ = lean_ctor_get(v_v_1695_, 5);
v_ltInst_x3f_1702_ = lean_ctor_get(v_v_1695_, 6);
v_lawfulOrderLTInst_x3f_1703_ = lean_ctor_get(v_v_1695_, 7);
v_isPreorderInst_x3f_1704_ = lean_ctor_get(v_v_1695_, 8);
v_orderedAddInst_x3f_1705_ = lean_ctor_get(v_v_1695_, 9);
v_isLinearInst_x3f_1706_ = lean_ctor_get(v_v_1695_, 10);
v_noNatDivInst_x3f_1707_ = lean_ctor_get(v_v_1695_, 11);
v_ringInst_x3f_1708_ = lean_ctor_get(v_v_1695_, 12);
v_commRingInst_x3f_1709_ = lean_ctor_get(v_v_1695_, 13);
v_orderedRingInst_x3f_1710_ = lean_ctor_get(v_v_1695_, 14);
v_fieldInst_x3f_1711_ = lean_ctor_get(v_v_1695_, 15);
v_charInst_x3f_1712_ = lean_ctor_get(v_v_1695_, 16);
v_zero_1713_ = lean_ctor_get(v_v_1695_, 17);
v_ofNatZero_1714_ = lean_ctor_get(v_v_1695_, 18);
v_one_x3f_1715_ = lean_ctor_get(v_v_1695_, 19);
v_leFn_x3f_1716_ = lean_ctor_get(v_v_1695_, 20);
v_ltFn_x3f_1717_ = lean_ctor_get(v_v_1695_, 21);
v_addFn_1718_ = lean_ctor_get(v_v_1695_, 22);
v_zsmulFn_1719_ = lean_ctor_get(v_v_1695_, 23);
v_nsmulFn_1720_ = lean_ctor_get(v_v_1695_, 24);
v_zsmulFn_x3f_1721_ = lean_ctor_get(v_v_1695_, 25);
v_nsmulFn_x3f_1722_ = lean_ctor_get(v_v_1695_, 26);
v_homomulFn_x3f_1723_ = lean_ctor_get(v_v_1695_, 27);
v_subFn_1724_ = lean_ctor_get(v_v_1695_, 28);
v_negFn_1725_ = lean_ctor_get(v_v_1695_, 29);
v_vars_1726_ = lean_ctor_get(v_v_1695_, 30);
v_varMap_1727_ = lean_ctor_get(v_v_1695_, 31);
v_lowers_1728_ = lean_ctor_get(v_v_1695_, 32);
v_uppers_1729_ = lean_ctor_get(v_v_1695_, 33);
v_diseqs_1730_ = lean_ctor_get(v_v_1695_, 34);
v_assignment_1731_ = lean_ctor_get(v_v_1695_, 35);
v_caseSplits_1732_ = lean_ctor_get_uint8(v_v_1695_, sizeof(void*)*42);
v_conflict_x3f_1733_ = lean_ctor_get(v_v_1695_, 36);
v_diseqSplits_1734_ = lean_ctor_get(v_v_1695_, 37);
v_elimEqs_1735_ = lean_ctor_get(v_v_1695_, 38);
v_elimStack_1736_ = lean_ctor_get(v_v_1695_, 39);
v_occurs_1737_ = lean_ctor_get(v_v_1695_, 40);
v_ignored_1738_ = lean_ctor_get(v_v_1695_, 41);
v_isSharedCheck_1752_ = !lean_is_exclusive(v_v_1695_);
if (v_isSharedCheck_1752_ == 0)
{
v___x_1740_ = v_v_1695_;
v_isShared_1741_ = v_isSharedCheck_1752_;
goto v_resetjp_1739_;
}
else
{
lean_inc(v_ignored_1738_);
lean_inc(v_occurs_1737_);
lean_inc(v_elimStack_1736_);
lean_inc(v_elimEqs_1735_);
lean_inc(v_diseqSplits_1734_);
lean_inc(v_conflict_x3f_1733_);
lean_inc(v_assignment_1731_);
lean_inc(v_diseqs_1730_);
lean_inc(v_uppers_1729_);
lean_inc(v_lowers_1728_);
lean_inc(v_varMap_1727_);
lean_inc(v_vars_1726_);
lean_inc(v_negFn_1725_);
lean_inc(v_subFn_1724_);
lean_inc(v_homomulFn_x3f_1723_);
lean_inc(v_nsmulFn_x3f_1722_);
lean_inc(v_zsmulFn_x3f_1721_);
lean_inc(v_nsmulFn_1720_);
lean_inc(v_zsmulFn_1719_);
lean_inc(v_addFn_1718_);
lean_inc(v_ltFn_x3f_1717_);
lean_inc(v_leFn_x3f_1716_);
lean_inc(v_one_x3f_1715_);
lean_inc(v_ofNatZero_1714_);
lean_inc(v_zero_1713_);
lean_inc(v_charInst_x3f_1712_);
lean_inc(v_fieldInst_x3f_1711_);
lean_inc(v_orderedRingInst_x3f_1710_);
lean_inc(v_commRingInst_x3f_1709_);
lean_inc(v_ringInst_x3f_1708_);
lean_inc(v_noNatDivInst_x3f_1707_);
lean_inc(v_isLinearInst_x3f_1706_);
lean_inc(v_orderedAddInst_x3f_1705_);
lean_inc(v_isPreorderInst_x3f_1704_);
lean_inc(v_lawfulOrderLTInst_x3f_1703_);
lean_inc(v_ltInst_x3f_1702_);
lean_inc(v_leInst_x3f_1701_);
lean_inc(v_intModuleInst_1700_);
lean_inc(v_u_1699_);
lean_inc(v_type_1698_);
lean_inc(v_ringId_x3f_1697_);
lean_inc(v_id_1696_);
lean_dec(v_v_1695_);
v___x_1740_ = lean_box(0);
v_isShared_1741_ = v_isSharedCheck_1752_;
goto v_resetjp_1739_;
}
v_resetjp_1739_:
{
lean_object* v___x_1742_; lean_object* v_xs_x27_1743_; lean_object* v___x_1744_; lean_object* v___x_1746_; 
v___x_1742_ = lean_box(0);
v_xs_x27_1743_ = lean_array_fset(v_structs_1682_, v_a_1679_, v___x_1742_);
v___x_1744_ = l_Lean_Meta_Grind_Arith_shrink(v_assignment_1731_, v_x_1680_);
if (v_isShared_1741_ == 0)
{
lean_ctor_set(v___x_1740_, 35, v___x_1744_);
v___x_1746_ = v___x_1740_;
goto v_reusejp_1745_;
}
else
{
lean_object* v_reuseFailAlloc_1751_; 
v_reuseFailAlloc_1751_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_1751_, 0, v_id_1696_);
lean_ctor_set(v_reuseFailAlloc_1751_, 1, v_ringId_x3f_1697_);
lean_ctor_set(v_reuseFailAlloc_1751_, 2, v_type_1698_);
lean_ctor_set(v_reuseFailAlloc_1751_, 3, v_u_1699_);
lean_ctor_set(v_reuseFailAlloc_1751_, 4, v_intModuleInst_1700_);
lean_ctor_set(v_reuseFailAlloc_1751_, 5, v_leInst_x3f_1701_);
lean_ctor_set(v_reuseFailAlloc_1751_, 6, v_ltInst_x3f_1702_);
lean_ctor_set(v_reuseFailAlloc_1751_, 7, v_lawfulOrderLTInst_x3f_1703_);
lean_ctor_set(v_reuseFailAlloc_1751_, 8, v_isPreorderInst_x3f_1704_);
lean_ctor_set(v_reuseFailAlloc_1751_, 9, v_orderedAddInst_x3f_1705_);
lean_ctor_set(v_reuseFailAlloc_1751_, 10, v_isLinearInst_x3f_1706_);
lean_ctor_set(v_reuseFailAlloc_1751_, 11, v_noNatDivInst_x3f_1707_);
lean_ctor_set(v_reuseFailAlloc_1751_, 12, v_ringInst_x3f_1708_);
lean_ctor_set(v_reuseFailAlloc_1751_, 13, v_commRingInst_x3f_1709_);
lean_ctor_set(v_reuseFailAlloc_1751_, 14, v_orderedRingInst_x3f_1710_);
lean_ctor_set(v_reuseFailAlloc_1751_, 15, v_fieldInst_x3f_1711_);
lean_ctor_set(v_reuseFailAlloc_1751_, 16, v_charInst_x3f_1712_);
lean_ctor_set(v_reuseFailAlloc_1751_, 17, v_zero_1713_);
lean_ctor_set(v_reuseFailAlloc_1751_, 18, v_ofNatZero_1714_);
lean_ctor_set(v_reuseFailAlloc_1751_, 19, v_one_x3f_1715_);
lean_ctor_set(v_reuseFailAlloc_1751_, 20, v_leFn_x3f_1716_);
lean_ctor_set(v_reuseFailAlloc_1751_, 21, v_ltFn_x3f_1717_);
lean_ctor_set(v_reuseFailAlloc_1751_, 22, v_addFn_1718_);
lean_ctor_set(v_reuseFailAlloc_1751_, 23, v_zsmulFn_1719_);
lean_ctor_set(v_reuseFailAlloc_1751_, 24, v_nsmulFn_1720_);
lean_ctor_set(v_reuseFailAlloc_1751_, 25, v_zsmulFn_x3f_1721_);
lean_ctor_set(v_reuseFailAlloc_1751_, 26, v_nsmulFn_x3f_1722_);
lean_ctor_set(v_reuseFailAlloc_1751_, 27, v_homomulFn_x3f_1723_);
lean_ctor_set(v_reuseFailAlloc_1751_, 28, v_subFn_1724_);
lean_ctor_set(v_reuseFailAlloc_1751_, 29, v_negFn_1725_);
lean_ctor_set(v_reuseFailAlloc_1751_, 30, v_vars_1726_);
lean_ctor_set(v_reuseFailAlloc_1751_, 31, v_varMap_1727_);
lean_ctor_set(v_reuseFailAlloc_1751_, 32, v_lowers_1728_);
lean_ctor_set(v_reuseFailAlloc_1751_, 33, v_uppers_1729_);
lean_ctor_set(v_reuseFailAlloc_1751_, 34, v_diseqs_1730_);
lean_ctor_set(v_reuseFailAlloc_1751_, 35, v___x_1744_);
lean_ctor_set(v_reuseFailAlloc_1751_, 36, v_conflict_x3f_1733_);
lean_ctor_set(v_reuseFailAlloc_1751_, 37, v_diseqSplits_1734_);
lean_ctor_set(v_reuseFailAlloc_1751_, 38, v_elimEqs_1735_);
lean_ctor_set(v_reuseFailAlloc_1751_, 39, v_elimStack_1736_);
lean_ctor_set(v_reuseFailAlloc_1751_, 40, v_occurs_1737_);
lean_ctor_set(v_reuseFailAlloc_1751_, 41, v_ignored_1738_);
lean_ctor_set_uint8(v_reuseFailAlloc_1751_, sizeof(void*)*42, v_caseSplits_1732_);
v___x_1746_ = v_reuseFailAlloc_1751_;
goto v_reusejp_1745_;
}
v_reusejp_1745_:
{
lean_object* v___x_1747_; lean_object* v___x_1749_; 
v___x_1747_ = lean_array_fset(v_xs_x27_1743_, v_a_1679_, v___x_1746_);
if (v_isShared_1694_ == 0)
{
lean_ctor_set(v___x_1693_, 0, v___x_1747_);
v___x_1749_ = v___x_1693_;
goto v_reusejp_1748_;
}
else
{
lean_object* v_reuseFailAlloc_1750_; 
v_reuseFailAlloc_1750_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1750_, 0, v___x_1747_);
lean_ctor_set(v_reuseFailAlloc_1750_, 1, v_typeIdOf_1683_);
lean_ctor_set(v_reuseFailAlloc_1750_, 2, v_exprToStructId_1684_);
lean_ctor_set(v_reuseFailAlloc_1750_, 3, v_exprToStructIdEntries_1685_);
lean_ctor_set(v_reuseFailAlloc_1750_, 4, v_forbiddenNatModules_1686_);
lean_ctor_set(v_reuseFailAlloc_1750_, 5, v_natStructs_1687_);
lean_ctor_set(v_reuseFailAlloc_1750_, 6, v_natTypeIdOf_1688_);
lean_ctor_set(v_reuseFailAlloc_1750_, 7, v_exprToNatStructId_1689_);
v___x_1749_ = v_reuseFailAlloc_1750_;
goto v_reusejp_1748_;
}
v_reusejp_1748_:
{
return v___x_1749_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0___boxed(lean_object* v_a_1762_, lean_object* v_x_1763_, lean_object* v_s_1764_){
_start:
{
lean_object* v_res_1765_; 
v_res_1765_ = l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0(v_a_1762_, v_x_1763_, v_s_1764_);
lean_dec(v_x_1763_);
lean_dec(v_a_1762_);
return v_res_1765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(lean_object* v_x_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_){
_start:
{
lean_object* v___f_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; 
lean_inc(v_a_1767_);
v___f_1770_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1770_, 0, v_a_1767_);
lean_closure_set(v___f_1770_, 1, v_x_1766_);
v___x_1771_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_1772_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1771_, v___f_1770_, v_a_1768_);
return v___x_1772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___boxed(lean_object* v_x_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_){
_start:
{
lean_object* v_res_1777_; 
v_res_1777_ = l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(v_x_1773_, v_a_1774_, v_a_1775_);
lean_dec(v_a_1775_);
lean_dec(v_a_1774_);
return v_res_1777_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom(lean_object* v_x_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_){
_start:
{
lean_object* v___x_1791_; 
v___x_1791_ = l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(v_x_1778_, v_a_1779_, v_a_1780_);
return v___x_1791_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___boxed(lean_object* v_x_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_){
_start:
{
lean_object* v_res_1805_; 
v_res_1805_ = l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom(v_x_1792_, v_a_1793_, v_a_1794_, v_a_1795_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_, v_a_1802_, v_a_1803_);
lean_dec(v_a_1803_);
lean_dec_ref(v_a_1802_);
lean_dec(v_a_1801_);
lean_dec_ref(v_a_1800_);
lean_dec(v_a_1799_);
lean_dec_ref(v_a_1798_);
lean_dec(v_a_1797_);
lean_dec_ref(v_a_1796_);
lean_dec(v_a_1795_);
lean_dec(v_a_1794_);
lean_dec(v_a_1793_);
return v_res_1805_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getVar(lean_object* v_x_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_, lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_){
_start:
{
lean_object* v___x_1819_; lean_object* v___x_1820_; 
v___x_1819_ = l_Lean_instInhabitedExpr;
v___x_1820_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_, v_a_1812_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_);
if (lean_ptr_tag(v___x_1820_) == 0)
{
lean_object* v_a_1821_; lean_object* v___x_1823_; uint8_t v_isShared_1824_; uint8_t v_isSharedCheck_1836_; 
v_a_1821_ = lean_ctor_get(v___x_1820_, 0);
v_isSharedCheck_1836_ = !lean_is_exclusive(v___x_1820_);
if (v_isSharedCheck_1836_ == 0)
{
v___x_1823_ = v___x_1820_;
v_isShared_1824_ = v_isSharedCheck_1836_;
goto v_resetjp_1822_;
}
else
{
lean_inc(v_a_1821_);
lean_dec(v___x_1820_);
v___x_1823_ = lean_box(0);
v_isShared_1824_ = v_isSharedCheck_1836_;
goto v_resetjp_1822_;
}
v_resetjp_1822_:
{
lean_object* v_vars_1825_; lean_object* v_size_1826_; uint8_t v___x_1827_; 
v_vars_1825_ = lean_ctor_get(v_a_1821_, 30);
lean_inc_ref(v_vars_1825_);
lean_dec(v_a_1821_);
v_size_1826_ = lean_ctor_get(v_vars_1825_, 2);
v___x_1827_ = lean_nat_dec_lt(v_x_1806_, v_size_1826_);
if (v___x_1827_ == 0)
{
lean_object* v___x_1828_; lean_object* v___x_1830_; 
lean_dec_ref(v_vars_1825_);
v___x_1828_ = l_outOfBounds___redArg(v___x_1819_);
if (v_isShared_1824_ == 0)
{
lean_ctor_set(v___x_1823_, 0, v___x_1828_);
v___x_1830_ = v___x_1823_;
goto v_reusejp_1829_;
}
else
{
lean_object* v_reuseFailAlloc_1831_; 
v_reuseFailAlloc_1831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1831_, 0, v___x_1828_);
v___x_1830_ = v_reuseFailAlloc_1831_;
goto v_reusejp_1829_;
}
v_reusejp_1829_:
{
return v___x_1830_;
}
}
else
{
lean_object* v___x_1832_; lean_object* v___x_1834_; 
v___x_1832_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1819_, v_vars_1825_, v_x_1806_);
lean_dec_ref(v_vars_1825_);
if (v_isShared_1824_ == 0)
{
lean_ctor_set(v___x_1823_, 0, v___x_1832_);
v___x_1834_ = v___x_1823_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v___x_1832_);
v___x_1834_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
return v___x_1834_;
}
}
}
}
else
{
lean_object* v_a_1837_; lean_object* v___x_1839_; uint8_t v_isShared_1840_; uint8_t v_isSharedCheck_1844_; 
v_a_1837_ = lean_ctor_get(v___x_1820_, 0);
v_isSharedCheck_1844_ = !lean_is_exclusive(v___x_1820_);
if (v_isSharedCheck_1844_ == 0)
{
v___x_1839_ = v___x_1820_;
v_isShared_1840_ = v_isSharedCheck_1844_;
goto v_resetjp_1838_;
}
else
{
lean_inc(v_a_1837_);
lean_dec(v___x_1820_);
v___x_1839_ = lean_box(0);
v_isShared_1840_ = v_isSharedCheck_1844_;
goto v_resetjp_1838_;
}
v_resetjp_1838_:
{
lean_object* v___x_1842_; 
if (v_isShared_1840_ == 0)
{
v___x_1842_ = v___x_1839_;
goto v_reusejp_1841_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v_a_1837_);
v___x_1842_ = v_reuseFailAlloc_1843_;
goto v_reusejp_1841_;
}
v_reusejp_1841_:
{
return v___x_1842_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getVar___boxed(lean_object* v_x_1845_, lean_object* v_a_1846_, lean_object* v_a_1847_, lean_object* v_a_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_, lean_object* v_a_1851_, lean_object* v_a_1852_, lean_object* v_a_1853_, lean_object* v_a_1854_, lean_object* v_a_1855_, lean_object* v_a_1856_, lean_object* v_a_1857_){
_start:
{
lean_object* v_res_1858_; 
v_res_1858_ = l_Lean_Meta_Grind_Arith_Linear_getVar(v_x_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_, v_a_1851_, v_a_1852_, v_a_1853_, v_a_1854_, v_a_1855_, v_a_1856_);
lean_dec(v_a_1856_);
lean_dec_ref(v_a_1855_);
lean_dec(v_a_1854_);
lean_dec_ref(v_a_1853_);
lean_dec(v_a_1852_);
lean_dec_ref(v_a_1851_);
lean_dec(v_a_1850_);
lean_dec_ref(v_a_1849_);
lean_dec(v_a_1848_);
lean_dec(v_a_1847_);
lean_dec(v_a_1846_);
lean_dec(v_x_1845_);
return v_res_1858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_inconsistent(lean_object* v_a_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_){
_start:
{
lean_object* v___x_1871_; 
v___x_1871_ = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_1860_);
if (lean_ptr_tag(v___x_1871_) == 0)
{
lean_object* v_a_1872_; uint8_t v___x_1873_; 
v_a_1872_ = lean_ctor_get(v___x_1871_, 0);
v___x_1873_ = lean_unbox(v_a_1872_);
if (v___x_1873_ == 0)
{
lean_object* v___x_1874_; 
lean_inc(v_a_1872_);
lean_dec_ref_known(v___x_1871_, 1);
v___x_1874_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1859_, v_a_1860_, v_a_1861_, v_a_1862_, v_a_1863_, v_a_1864_, v_a_1865_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_);
if (lean_ptr_tag(v___x_1874_) == 0)
{
lean_object* v_a_1875_; lean_object* v___x_1877_; uint8_t v_isShared_1878_; uint8_t v_isSharedCheck_1888_; 
v_a_1875_ = lean_ctor_get(v___x_1874_, 0);
v_isSharedCheck_1888_ = !lean_is_exclusive(v___x_1874_);
if (v_isSharedCheck_1888_ == 0)
{
v___x_1877_ = v___x_1874_;
v_isShared_1878_ = v_isSharedCheck_1888_;
goto v_resetjp_1876_;
}
else
{
lean_inc(v_a_1875_);
lean_dec(v___x_1874_);
v___x_1877_ = lean_box(0);
v_isShared_1878_ = v_isSharedCheck_1888_;
goto v_resetjp_1876_;
}
v_resetjp_1876_:
{
lean_object* v_conflict_x3f_1879_; 
v_conflict_x3f_1879_ = lean_ctor_get(v_a_1875_, 36);
lean_inc(v_conflict_x3f_1879_);
lean_dec(v_a_1875_);
if (!lean_is_scalar(v_conflict_x3f_1879_))
{
uint8_t v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1886_; 
lean_dec_ref_known(v_conflict_x3f_1879_, 1);
lean_dec(v_a_1872_);
v___x_1883_ = 1;
v___x_1884_ = lean_box(v___x_1883_);
if (v_isShared_1878_ == 0)
{
lean_ctor_set(v___x_1877_, 0, v___x_1884_);
v___x_1886_ = v___x_1877_;
goto v_reusejp_1885_;
}
else
{
lean_object* v_reuseFailAlloc_1887_; 
v_reuseFailAlloc_1887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1887_, 0, v___x_1884_);
v___x_1886_ = v_reuseFailAlloc_1887_;
goto v_reusejp_1885_;
}
v_reusejp_1885_:
{
return v___x_1886_;
}
}
else
{
lean_object* v___x_1881_; 
if (v_isShared_1878_ == 0)
{
lean_ctor_set(v___x_1877_, 0, v_a_1872_);
v___x_1881_ = v___x_1877_;
goto v_reusejp_1880_;
}
else
{
lean_object* v_reuseFailAlloc_1882_; 
v_reuseFailAlloc_1882_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1882_, 0, v_a_1872_);
v___x_1881_ = v_reuseFailAlloc_1882_;
goto v_reusejp_1880_;
}
v_reusejp_1880_:
{
return v___x_1881_;
}
}
}
}
else
{
lean_object* v_a_1889_; lean_object* v___x_1891_; uint8_t v_isShared_1892_; uint8_t v_isSharedCheck_1896_; 
lean_dec(v_a_1872_);
v_a_1889_ = lean_ctor_get(v___x_1874_, 0);
v_isSharedCheck_1896_ = !lean_is_exclusive(v___x_1874_);
if (v_isSharedCheck_1896_ == 0)
{
v___x_1891_ = v___x_1874_;
v_isShared_1892_ = v_isSharedCheck_1896_;
goto v_resetjp_1890_;
}
else
{
lean_inc(v_a_1889_);
lean_dec(v___x_1874_);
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
v_reuseFailAlloc_1895_ = lean_alloc_ctor(1, 1, 0);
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
}
else
{
return v___x_1871_;
}
}
else
{
return v___x_1871_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_inconsistent___boxed(lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_){
_start:
{
lean_object* v_res_1909_; 
v_res_1909_ = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v_a_1897_, v_a_1898_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_);
lean_dec(v_a_1907_);
lean_dec_ref(v_a_1906_);
lean_dec(v_a_1905_);
lean_dec_ref(v_a_1904_);
lean_dec(v_a_1903_);
lean_dec_ref(v_a_1902_);
lean_dec(v_a_1901_);
lean_dec_ref(v_a_1900_);
lean_dec(v_a_1899_);
lean_dec(v_a_1898_);
lean_dec(v_a_1897_);
return v_res_1909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_eliminated(lean_object* v_x_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_){
_start:
{
lean_object* v___x_1923_; lean_object* v___x_1924_; 
v___x_1923_ = lean_box(0);
v___x_1924_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1911_, v_a_1912_, v_a_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_);
if (lean_ptr_tag(v___x_1924_) == 0)
{
lean_object* v_a_1925_; lean_object* v___x_1927_; uint8_t v_isShared_1928_; uint8_t v_isSharedCheck_1946_; 
v_a_1925_ = lean_ctor_get(v___x_1924_, 0);
v_isSharedCheck_1946_ = !lean_is_exclusive(v___x_1924_);
if (v_isSharedCheck_1946_ == 0)
{
v___x_1927_ = v___x_1924_;
v_isShared_1928_ = v_isSharedCheck_1946_;
goto v_resetjp_1926_;
}
else
{
lean_inc(v_a_1925_);
lean_dec(v___x_1924_);
v___x_1927_ = lean_box(0);
v_isShared_1928_ = v_isSharedCheck_1946_;
goto v_resetjp_1926_;
}
v_resetjp_1926_:
{
lean_object* v___y_1930_; lean_object* v_elimEqs_1941_; lean_object* v_size_1942_; uint8_t v___x_1943_; 
v_elimEqs_1941_ = lean_ctor_get(v_a_1925_, 38);
lean_inc_ref(v_elimEqs_1941_);
lean_dec(v_a_1925_);
v_size_1942_ = lean_ctor_get(v_elimEqs_1941_, 2);
v___x_1943_ = lean_nat_dec_lt(v_x_1910_, v_size_1942_);
if (v___x_1943_ == 0)
{
lean_object* v___x_1944_; 
lean_dec_ref(v_elimEqs_1941_);
v___x_1944_ = l_outOfBounds___redArg(v___x_1923_);
v___y_1930_ = v___x_1944_;
goto v___jp_1929_;
}
else
{
lean_object* v___x_1945_; 
v___x_1945_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1923_, v_elimEqs_1941_, v_x_1910_);
lean_dec_ref(v_elimEqs_1941_);
v___y_1930_ = v___x_1945_;
goto v___jp_1929_;
}
v___jp_1929_:
{
if (!lean_is_scalar(v___y_1930_))
{
uint8_t v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1939_; 
lean_dec_ref_known(v___y_1930_, 1);
v___x_1936_ = 1;
v___x_1937_ = lean_box(v___x_1936_);
if (v_isShared_1928_ == 0)
{
lean_ctor_set(v___x_1927_, 0, v___x_1937_);
v___x_1939_ = v___x_1927_;
goto v_reusejp_1938_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v___x_1937_);
v___x_1939_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1938_;
}
v_reusejp_1938_:
{
return v___x_1939_;
}
}
else
{
uint8_t v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1934_; 
v___x_1931_ = 0;
v___x_1932_ = lean_box(v___x_1931_);
if (v_isShared_1928_ == 0)
{
lean_ctor_set(v___x_1927_, 0, v___x_1932_);
v___x_1934_ = v___x_1927_;
goto v_reusejp_1933_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v___x_1932_);
v___x_1934_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1933_;
}
v_reusejp_1933_:
{
return v___x_1934_;
}
}
}
}
}
else
{
lean_object* v_a_1947_; lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_1954_; 
v_a_1947_ = lean_ctor_get(v___x_1924_, 0);
v_isSharedCheck_1954_ = !lean_is_exclusive(v___x_1924_);
if (v_isSharedCheck_1954_ == 0)
{
v___x_1949_ = v___x_1924_;
v_isShared_1950_ = v_isSharedCheck_1954_;
goto v_resetjp_1948_;
}
else
{
lean_inc(v_a_1947_);
lean_dec(v___x_1924_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_1954_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___x_1952_; 
if (v_isShared_1950_ == 0)
{
v___x_1952_ = v___x_1949_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v_a_1947_);
v___x_1952_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
return v___x_1952_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_eliminated___boxed(lean_object* v_x_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_){
_start:
{
lean_object* v_res_1968_; 
v_res_1968_ = l_Lean_Meta_Grind_Arith_Linear_eliminated(v_x_1955_, v_a_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v_a_1966_);
lean_dec(v_a_1966_);
lean_dec_ref(v_a_1965_);
lean_dec(v_a_1964_);
lean_dec_ref(v_a_1963_);
lean_dec(v_a_1962_);
lean_dec_ref(v_a_1961_);
lean_dec(v_a_1960_);
lean_dec_ref(v_a_1959_);
lean_dec(v_a_1958_);
lean_dec(v_a_1957_);
lean_dec(v_a_1956_);
lean_dec(v_x_1955_);
return v_res_1968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOccursOf(lean_object* v_x_1969_, lean_object* v_a_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_){
_start:
{
lean_object* v___x_1982_; 
v___x_1982_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1970_, v_a_1971_, v_a_1972_, v_a_1973_, v_a_1974_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_);
if (lean_ptr_tag(v___x_1982_) == 0)
{
lean_object* v_a_1983_; lean_object* v___x_1985_; uint8_t v_isShared_1986_; uint8_t v_isSharedCheck_1999_; 
v_a_1983_ = lean_ctor_get(v___x_1982_, 0);
v_isSharedCheck_1999_ = !lean_is_exclusive(v___x_1982_);
if (v_isSharedCheck_1999_ == 0)
{
v___x_1985_ = v___x_1982_;
v_isShared_1986_ = v_isSharedCheck_1999_;
goto v_resetjp_1984_;
}
else
{
lean_inc(v_a_1983_);
lean_dec(v___x_1982_);
v___x_1985_ = lean_box(0);
v_isShared_1986_ = v_isSharedCheck_1999_;
goto v_resetjp_1984_;
}
v_resetjp_1984_:
{
lean_object* v_occurs_1987_; lean_object* v_size_1988_; lean_object* v___x_1989_; uint8_t v___x_1990_; 
v_occurs_1987_ = lean_ctor_get(v_a_1983_, 40);
lean_inc_ref(v_occurs_1987_);
lean_dec(v_a_1983_);
v_size_1988_ = lean_ctor_get(v_occurs_1987_, 2);
v___x_1989_ = lean_box(1);
v___x_1990_ = lean_nat_dec_lt(v_x_1969_, v_size_1988_);
if (v___x_1990_ == 0)
{
lean_object* v___x_1991_; lean_object* v___x_1993_; 
lean_dec_ref(v_occurs_1987_);
v___x_1991_ = l_outOfBounds___redArg(v___x_1989_);
if (v_isShared_1986_ == 0)
{
lean_ctor_set(v___x_1985_, 0, v___x_1991_);
v___x_1993_ = v___x_1985_;
goto v_reusejp_1992_;
}
else
{
lean_object* v_reuseFailAlloc_1994_; 
v_reuseFailAlloc_1994_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1994_, 0, v___x_1991_);
v___x_1993_ = v_reuseFailAlloc_1994_;
goto v_reusejp_1992_;
}
v_reusejp_1992_:
{
return v___x_1993_;
}
}
else
{
lean_object* v___x_1995_; lean_object* v___x_1997_; 
v___x_1995_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1989_, v_occurs_1987_, v_x_1969_);
lean_dec_ref(v_occurs_1987_);
if (v_isShared_1986_ == 0)
{
lean_ctor_set(v___x_1985_, 0, v___x_1995_);
v___x_1997_ = v___x_1985_;
goto v_reusejp_1996_;
}
else
{
lean_object* v_reuseFailAlloc_1998_; 
v_reuseFailAlloc_1998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1998_, 0, v___x_1995_);
v___x_1997_ = v_reuseFailAlloc_1998_;
goto v_reusejp_1996_;
}
v_reusejp_1996_:
{
return v___x_1997_;
}
}
}
}
else
{
lean_object* v_a_2000_; lean_object* v___x_2002_; uint8_t v_isShared_2003_; uint8_t v_isSharedCheck_2007_; 
v_a_2000_ = lean_ctor_get(v___x_1982_, 0);
v_isSharedCheck_2007_ = !lean_is_exclusive(v___x_1982_);
if (v_isSharedCheck_2007_ == 0)
{
v___x_2002_ = v___x_1982_;
v_isShared_2003_ = v_isSharedCheck_2007_;
goto v_resetjp_2001_;
}
else
{
lean_inc(v_a_2000_);
lean_dec(v___x_1982_);
v___x_2002_ = lean_box(0);
v_isShared_2003_ = v_isSharedCheck_2007_;
goto v_resetjp_2001_;
}
v_resetjp_2001_:
{
lean_object* v___x_2005_; 
if (v_isShared_2003_ == 0)
{
v___x_2005_ = v___x_2002_;
goto v_reusejp_2004_;
}
else
{
lean_object* v_reuseFailAlloc_2006_; 
v_reuseFailAlloc_2006_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2006_, 0, v_a_2000_);
v___x_2005_ = v_reuseFailAlloc_2006_;
goto v_reusejp_2004_;
}
v_reusejp_2004_:
{
return v___x_2005_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOccursOf___boxed(lean_object* v_x_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_, lean_object* v_a_2017_, lean_object* v_a_2018_, lean_object* v_a_2019_, lean_object* v_a_2020_){
_start:
{
lean_object* v_res_2021_; 
v_res_2021_ = l_Lean_Meta_Grind_Arith_Linear_getOccursOf(v_x_2008_, v_a_2009_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_, v_a_2014_, v_a_2015_, v_a_2016_, v_a_2017_, v_a_2018_, v_a_2019_);
lean_dec(v_a_2019_);
lean_dec_ref(v_a_2018_);
lean_dec(v_a_2017_);
lean_dec_ref(v_a_2016_);
lean_dec(v_a_2015_);
lean_dec_ref(v_a_2014_);
lean_dec(v_a_2013_);
lean_dec_ref(v_a_2012_);
lean_dec(v_a_2011_);
lean_dec(v_a_2010_);
lean_dec(v_a_2009_);
lean_dec(v_x_2008_);
return v_res_2021_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(lean_object* v_k_2022_, lean_object* v_t_2023_){
_start:
{
if (!lean_is_scalar(v_t_2023_))
{
lean_object* v_k_2024_; lean_object* v_l_2025_; lean_object* v_r_2026_; uint8_t v___x_2027_; 
v_k_2024_ = lean_ctor_get(v_t_2023_, 1);
v_l_2025_ = lean_ctor_get(v_t_2023_, 3);
v_r_2026_ = lean_ctor_get(v_t_2023_, 4);
v___x_2027_ = lean_nat_dec_lt(v_k_2022_, v_k_2024_);
if (v___x_2027_ == 0)
{
uint8_t v___x_2028_; 
v___x_2028_ = lean_nat_dec_eq(v_k_2022_, v_k_2024_);
if (v___x_2028_ == 0)
{
v_t_2023_ = v_r_2026_;
goto _start;
}
else
{
return v___x_2028_;
}
}
else
{
v_t_2023_ = v_l_2025_;
goto _start;
}
}
else
{
uint8_t v___x_2031_; 
v___x_2031_ = 0;
return v___x_2031_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg___boxed(lean_object* v_k_2032_, lean_object* v_t_2033_){
_start:
{
uint8_t v_res_2034_; lean_object* v_r_2035_; 
v_res_2034_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_k_2032_, v_t_2033_);
lean_dec(v_t_2033_);
lean_dec(v_k_2032_);
v_r_2035_ = lean_box(v_res_2034_);
return v_r_2035_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(lean_object* v_k_2036_, lean_object* v_v_2037_, lean_object* v_t_2038_){
_start:
{
if (!lean_is_scalar(v_t_2038_))
{
lean_object* v_size_2039_; lean_object* v_k_2040_; lean_object* v_v_2041_; lean_object* v_l_2042_; lean_object* v_r_2043_; lean_object* v___x_2045_; uint8_t v_isShared_2046_; uint8_t v_isSharedCheck_2324_; 
v_size_2039_ = lean_ctor_get(v_t_2038_, 0);
v_k_2040_ = lean_ctor_get(v_t_2038_, 1);
v_v_2041_ = lean_ctor_get(v_t_2038_, 2);
v_l_2042_ = lean_ctor_get(v_t_2038_, 3);
v_r_2043_ = lean_ctor_get(v_t_2038_, 4);
v_isSharedCheck_2324_ = !lean_is_exclusive(v_t_2038_);
if (v_isSharedCheck_2324_ == 0)
{
v___x_2045_ = v_t_2038_;
v_isShared_2046_ = v_isSharedCheck_2324_;
goto v_resetjp_2044_;
}
else
{
lean_inc(v_r_2043_);
lean_inc(v_l_2042_);
lean_inc(v_v_2041_);
lean_inc(v_k_2040_);
lean_inc(v_size_2039_);
lean_dec(v_t_2038_);
v___x_2045_ = lean_box(0);
v_isShared_2046_ = v_isSharedCheck_2324_;
goto v_resetjp_2044_;
}
v_resetjp_2044_:
{
uint8_t v___x_2047_; 
v___x_2047_ = lean_nat_dec_lt(v_k_2036_, v_k_2040_);
if (v___x_2047_ == 0)
{
uint8_t v___x_2048_; 
v___x_2048_ = lean_nat_dec_eq(v_k_2036_, v_k_2040_);
if (v___x_2048_ == 0)
{
lean_object* v_impl_2049_; lean_object* v___x_2050_; 
lean_dec(v_size_2039_);
v_impl_2049_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_k_2036_, v_v_2037_, v_r_2043_);
v___x_2050_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_2042_))
{
lean_object* v_size_2051_; lean_object* v_size_2052_; lean_object* v_k_2053_; lean_object* v_v_2054_; lean_object* v_l_2055_; lean_object* v_r_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; uint8_t v___x_2059_; 
v_size_2051_ = lean_ctor_get(v_l_2042_, 0);
v_size_2052_ = lean_ctor_get(v_impl_2049_, 0);
v_k_2053_ = lean_ctor_get(v_impl_2049_, 1);
v_v_2054_ = lean_ctor_get(v_impl_2049_, 2);
v_l_2055_ = lean_ctor_get(v_impl_2049_, 3);
lean_inc(v_l_2055_);
v_r_2056_ = lean_ctor_get(v_impl_2049_, 4);
v___x_2057_ = lean_unsigned_to_nat(3u);
v___x_2058_ = lean_nat_mul(v___x_2057_, v_size_2051_);
v___x_2059_ = lean_nat_dec_lt(v___x_2058_, v_size_2052_);
lean_dec(v___x_2058_);
if (v___x_2059_ == 0)
{
lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2063_; 
lean_dec(v_l_2055_);
v___x_2060_ = lean_nat_add(v___x_2050_, v_size_2051_);
v___x_2061_ = lean_nat_add(v___x_2060_, v_size_2052_);
lean_dec(v___x_2060_);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v_impl_2049_);
lean_ctor_set(v___x_2045_, 0, v___x_2061_);
v___x_2063_ = v___x_2045_;
goto v_reusejp_2062_;
}
else
{
lean_object* v_reuseFailAlloc_2064_; 
v_reuseFailAlloc_2064_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2064_, 0, v___x_2061_);
lean_ctor_set(v_reuseFailAlloc_2064_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2064_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2064_, 3, v_l_2042_);
lean_ctor_set(v_reuseFailAlloc_2064_, 4, v_impl_2049_);
v___x_2063_ = v_reuseFailAlloc_2064_;
goto v_reusejp_2062_;
}
v_reusejp_2062_:
{
return v___x_2063_;
}
}
else
{
lean_object* v___x_2066_; uint8_t v_isShared_2067_; uint8_t v_isSharedCheck_2128_; 
lean_inc(v_r_2056_);
lean_inc(v_v_2054_);
lean_inc(v_k_2053_);
lean_inc(v_size_2052_);
v_isSharedCheck_2128_ = !lean_is_exclusive(v_impl_2049_);
if (v_isSharedCheck_2128_ == 0)
{
lean_object* v_unused_2129_; lean_object* v_unused_2130_; lean_object* v_unused_2131_; lean_object* v_unused_2132_; lean_object* v_unused_2133_; 
v_unused_2129_ = lean_ctor_get(v_impl_2049_, 4);
lean_dec(v_unused_2129_);
v_unused_2130_ = lean_ctor_get(v_impl_2049_, 3);
lean_dec(v_unused_2130_);
v_unused_2131_ = lean_ctor_get(v_impl_2049_, 2);
lean_dec(v_unused_2131_);
v_unused_2132_ = lean_ctor_get(v_impl_2049_, 1);
lean_dec(v_unused_2132_);
v_unused_2133_ = lean_ctor_get(v_impl_2049_, 0);
lean_dec(v_unused_2133_);
v___x_2066_ = v_impl_2049_;
v_isShared_2067_ = v_isSharedCheck_2128_;
goto v_resetjp_2065_;
}
else
{
lean_dec(v_impl_2049_);
v___x_2066_ = lean_box(0);
v_isShared_2067_ = v_isSharedCheck_2128_;
goto v_resetjp_2065_;
}
v_resetjp_2065_:
{
lean_object* v_size_2068_; lean_object* v_k_2069_; lean_object* v_v_2070_; lean_object* v_l_2071_; lean_object* v_r_2072_; lean_object* v_size_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; uint8_t v___x_2076_; 
v_size_2068_ = lean_ctor_get(v_l_2055_, 0);
v_k_2069_ = lean_ctor_get(v_l_2055_, 1);
v_v_2070_ = lean_ctor_get(v_l_2055_, 2);
v_l_2071_ = lean_ctor_get(v_l_2055_, 3);
v_r_2072_ = lean_ctor_get(v_l_2055_, 4);
v_size_2073_ = lean_ctor_get(v_r_2056_, 0);
v___x_2074_ = lean_unsigned_to_nat(2u);
v___x_2075_ = lean_nat_mul(v___x_2074_, v_size_2073_);
v___x_2076_ = lean_nat_dec_lt(v_size_2068_, v___x_2075_);
lean_dec(v___x_2075_);
if (v___x_2076_ == 0)
{
lean_object* v___x_2078_; uint8_t v_isShared_2079_; uint8_t v_isSharedCheck_2104_; 
lean_inc(v_r_2072_);
lean_inc(v_l_2071_);
lean_inc(v_v_2070_);
lean_inc(v_k_2069_);
v_isSharedCheck_2104_ = !lean_is_exclusive(v_l_2055_);
if (v_isSharedCheck_2104_ == 0)
{
lean_object* v_unused_2105_; lean_object* v_unused_2106_; lean_object* v_unused_2107_; lean_object* v_unused_2108_; lean_object* v_unused_2109_; 
v_unused_2105_ = lean_ctor_get(v_l_2055_, 4);
lean_dec(v_unused_2105_);
v_unused_2106_ = lean_ctor_get(v_l_2055_, 3);
lean_dec(v_unused_2106_);
v_unused_2107_ = lean_ctor_get(v_l_2055_, 2);
lean_dec(v_unused_2107_);
v_unused_2108_ = lean_ctor_get(v_l_2055_, 1);
lean_dec(v_unused_2108_);
v_unused_2109_ = lean_ctor_get(v_l_2055_, 0);
lean_dec(v_unused_2109_);
v___x_2078_ = v_l_2055_;
v_isShared_2079_ = v_isSharedCheck_2104_;
goto v_resetjp_2077_;
}
else
{
lean_dec(v_l_2055_);
v___x_2078_ = lean_box(0);
v_isShared_2079_ = v_isSharedCheck_2104_;
goto v_resetjp_2077_;
}
v_resetjp_2077_:
{
lean_object* v___x_2080_; lean_object* v___x_2081_; lean_object* v___y_2083_; lean_object* v___y_2084_; lean_object* v___y_2085_; lean_object* v___y_2094_; 
v___x_2080_ = lean_nat_add(v___x_2050_, v_size_2051_);
v___x_2081_ = lean_nat_add(v___x_2080_, v_size_2052_);
lean_dec(v_size_2052_);
if (!lean_is_scalar(v_l_2071_))
{
lean_object* v_size_2102_; 
v_size_2102_ = lean_ctor_get(v_l_2071_, 0);
lean_inc(v_size_2102_);
v___y_2094_ = v_size_2102_;
goto v___jp_2093_;
}
else
{
lean_object* v___x_2103_; 
v___x_2103_ = lean_unsigned_to_nat(0u);
v___y_2094_ = v___x_2103_;
goto v___jp_2093_;
}
v___jp_2082_:
{
lean_object* v___x_2086_; lean_object* v___x_2088_; 
v___x_2086_ = lean_nat_add(v___y_2084_, v___y_2085_);
lean_dec(v___y_2085_);
lean_dec(v___y_2084_);
if (v_isShared_2079_ == 0)
{
lean_ctor_set(v___x_2078_, 4, v_r_2056_);
lean_ctor_set(v___x_2078_, 3, v_r_2072_);
lean_ctor_set(v___x_2078_, 2, v_v_2054_);
lean_ctor_set(v___x_2078_, 1, v_k_2053_);
lean_ctor_set(v___x_2078_, 0, v___x_2086_);
v___x_2088_ = v___x_2078_;
goto v_reusejp_2087_;
}
else
{
lean_object* v_reuseFailAlloc_2092_; 
v_reuseFailAlloc_2092_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2092_, 0, v___x_2086_);
lean_ctor_set(v_reuseFailAlloc_2092_, 1, v_k_2053_);
lean_ctor_set(v_reuseFailAlloc_2092_, 2, v_v_2054_);
lean_ctor_set(v_reuseFailAlloc_2092_, 3, v_r_2072_);
lean_ctor_set(v_reuseFailAlloc_2092_, 4, v_r_2056_);
v___x_2088_ = v_reuseFailAlloc_2092_;
goto v_reusejp_2087_;
}
v_reusejp_2087_:
{
lean_object* v___x_2090_; 
if (v_isShared_2067_ == 0)
{
lean_ctor_set(v___x_2066_, 4, v___x_2088_);
lean_ctor_set(v___x_2066_, 3, v___y_2083_);
lean_ctor_set(v___x_2066_, 2, v_v_2070_);
lean_ctor_set(v___x_2066_, 1, v_k_2069_);
lean_ctor_set(v___x_2066_, 0, v___x_2081_);
v___x_2090_ = v___x_2066_;
goto v_reusejp_2089_;
}
else
{
lean_object* v_reuseFailAlloc_2091_; 
v_reuseFailAlloc_2091_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2091_, 0, v___x_2081_);
lean_ctor_set(v_reuseFailAlloc_2091_, 1, v_k_2069_);
lean_ctor_set(v_reuseFailAlloc_2091_, 2, v_v_2070_);
lean_ctor_set(v_reuseFailAlloc_2091_, 3, v___y_2083_);
lean_ctor_set(v_reuseFailAlloc_2091_, 4, v___x_2088_);
v___x_2090_ = v_reuseFailAlloc_2091_;
goto v_reusejp_2089_;
}
v_reusejp_2089_:
{
return v___x_2090_;
}
}
}
v___jp_2093_:
{
lean_object* v___x_2095_; lean_object* v___x_2097_; 
v___x_2095_ = lean_nat_add(v___x_2080_, v___y_2094_);
lean_dec(v___y_2094_);
lean_dec(v___x_2080_);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v_l_2071_);
lean_ctor_set(v___x_2045_, 0, v___x_2095_);
v___x_2097_ = v___x_2045_;
goto v_reusejp_2096_;
}
else
{
lean_object* v_reuseFailAlloc_2101_; 
v_reuseFailAlloc_2101_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2101_, 0, v___x_2095_);
lean_ctor_set(v_reuseFailAlloc_2101_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2101_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2101_, 3, v_l_2042_);
lean_ctor_set(v_reuseFailAlloc_2101_, 4, v_l_2071_);
v___x_2097_ = v_reuseFailAlloc_2101_;
goto v_reusejp_2096_;
}
v_reusejp_2096_:
{
lean_object* v___x_2098_; 
v___x_2098_ = lean_nat_add(v___x_2050_, v_size_2073_);
if (!lean_is_scalar(v_r_2072_))
{
lean_object* v_size_2099_; 
v_size_2099_ = lean_ctor_get(v_r_2072_, 0);
lean_inc(v_size_2099_);
v___y_2083_ = v___x_2097_;
v___y_2084_ = v___x_2098_;
v___y_2085_ = v_size_2099_;
goto v___jp_2082_;
}
else
{
lean_object* v___x_2100_; 
v___x_2100_ = lean_unsigned_to_nat(0u);
v___y_2083_ = v___x_2097_;
v___y_2084_ = v___x_2098_;
v___y_2085_ = v___x_2100_;
goto v___jp_2082_;
}
}
}
}
}
else
{
lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___x_2114_; 
lean_del_object(v___x_2045_);
v___x_2110_ = lean_nat_add(v___x_2050_, v_size_2051_);
v___x_2111_ = lean_nat_add(v___x_2110_, v_size_2052_);
lean_dec(v_size_2052_);
v___x_2112_ = lean_nat_add(v___x_2110_, v_size_2068_);
lean_dec(v___x_2110_);
lean_inc_ref(v_l_2042_);
if (v_isShared_2067_ == 0)
{
lean_ctor_set(v___x_2066_, 4, v_l_2055_);
lean_ctor_set(v___x_2066_, 3, v_l_2042_);
lean_ctor_set(v___x_2066_, 2, v_v_2041_);
lean_ctor_set(v___x_2066_, 1, v_k_2040_);
lean_ctor_set(v___x_2066_, 0, v___x_2112_);
v___x_2114_ = v___x_2066_;
goto v_reusejp_2113_;
}
else
{
lean_object* v_reuseFailAlloc_2127_; 
v_reuseFailAlloc_2127_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2127_, 0, v___x_2112_);
lean_ctor_set(v_reuseFailAlloc_2127_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2127_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2127_, 3, v_l_2042_);
lean_ctor_set(v_reuseFailAlloc_2127_, 4, v_l_2055_);
v___x_2114_ = v_reuseFailAlloc_2127_;
goto v_reusejp_2113_;
}
v_reusejp_2113_:
{
lean_object* v___x_2116_; uint8_t v_isShared_2117_; uint8_t v_isSharedCheck_2121_; 
v_isSharedCheck_2121_ = !lean_is_exclusive(v_l_2042_);
if (v_isSharedCheck_2121_ == 0)
{
lean_object* v_unused_2122_; lean_object* v_unused_2123_; lean_object* v_unused_2124_; lean_object* v_unused_2125_; lean_object* v_unused_2126_; 
v_unused_2122_ = lean_ctor_get(v_l_2042_, 4);
lean_dec(v_unused_2122_);
v_unused_2123_ = lean_ctor_get(v_l_2042_, 3);
lean_dec(v_unused_2123_);
v_unused_2124_ = lean_ctor_get(v_l_2042_, 2);
lean_dec(v_unused_2124_);
v_unused_2125_ = lean_ctor_get(v_l_2042_, 1);
lean_dec(v_unused_2125_);
v_unused_2126_ = lean_ctor_get(v_l_2042_, 0);
lean_dec(v_unused_2126_);
v___x_2116_ = v_l_2042_;
v_isShared_2117_ = v_isSharedCheck_2121_;
goto v_resetjp_2115_;
}
else
{
lean_dec(v_l_2042_);
v___x_2116_ = lean_box(0);
v_isShared_2117_ = v_isSharedCheck_2121_;
goto v_resetjp_2115_;
}
v_resetjp_2115_:
{
lean_object* v___x_2119_; 
if (v_isShared_2117_ == 0)
{
lean_ctor_set(v___x_2116_, 4, v_r_2056_);
lean_ctor_set(v___x_2116_, 3, v___x_2114_);
lean_ctor_set(v___x_2116_, 2, v_v_2054_);
lean_ctor_set(v___x_2116_, 1, v_k_2053_);
lean_ctor_set(v___x_2116_, 0, v___x_2111_);
v___x_2119_ = v___x_2116_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2120_; 
v_reuseFailAlloc_2120_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2120_, 0, v___x_2111_);
lean_ctor_set(v_reuseFailAlloc_2120_, 1, v_k_2053_);
lean_ctor_set(v_reuseFailAlloc_2120_, 2, v_v_2054_);
lean_ctor_set(v_reuseFailAlloc_2120_, 3, v___x_2114_);
lean_ctor_set(v_reuseFailAlloc_2120_, 4, v_r_2056_);
v___x_2119_ = v_reuseFailAlloc_2120_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
return v___x_2119_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2134_; 
v_l_2134_ = lean_ctor_get(v_impl_2049_, 3);
lean_inc(v_l_2134_);
if (!lean_is_scalar(v_l_2134_))
{
lean_object* v_r_2135_; lean_object* v_k_2136_; lean_object* v_v_2137_; lean_object* v___x_2139_; uint8_t v_isShared_2140_; uint8_t v_isSharedCheck_2160_; 
v_r_2135_ = lean_ctor_get(v_impl_2049_, 4);
v_k_2136_ = lean_ctor_get(v_impl_2049_, 1);
v_v_2137_ = lean_ctor_get(v_impl_2049_, 2);
v_isSharedCheck_2160_ = !lean_is_exclusive(v_impl_2049_);
if (v_isSharedCheck_2160_ == 0)
{
lean_object* v_unused_2161_; lean_object* v_unused_2162_; 
v_unused_2161_ = lean_ctor_get(v_impl_2049_, 3);
lean_dec(v_unused_2161_);
v_unused_2162_ = lean_ctor_get(v_impl_2049_, 0);
lean_dec(v_unused_2162_);
v___x_2139_ = v_impl_2049_;
v_isShared_2140_ = v_isSharedCheck_2160_;
goto v_resetjp_2138_;
}
else
{
lean_inc(v_r_2135_);
lean_inc(v_v_2137_);
lean_inc(v_k_2136_);
lean_dec(v_impl_2049_);
v___x_2139_ = lean_box(0);
v_isShared_2140_ = v_isSharedCheck_2160_;
goto v_resetjp_2138_;
}
v_resetjp_2138_:
{
lean_object* v_k_2141_; lean_object* v_v_2142_; lean_object* v___x_2144_; uint8_t v_isShared_2145_; uint8_t v_isSharedCheck_2156_; 
v_k_2141_ = lean_ctor_get(v_l_2134_, 1);
v_v_2142_ = lean_ctor_get(v_l_2134_, 2);
v_isSharedCheck_2156_ = !lean_is_exclusive(v_l_2134_);
if (v_isSharedCheck_2156_ == 0)
{
lean_object* v_unused_2157_; lean_object* v_unused_2158_; lean_object* v_unused_2159_; 
v_unused_2157_ = lean_ctor_get(v_l_2134_, 4);
lean_dec(v_unused_2157_);
v_unused_2158_ = lean_ctor_get(v_l_2134_, 3);
lean_dec(v_unused_2158_);
v_unused_2159_ = lean_ctor_get(v_l_2134_, 0);
lean_dec(v_unused_2159_);
v___x_2144_ = v_l_2134_;
v_isShared_2145_ = v_isSharedCheck_2156_;
goto v_resetjp_2143_;
}
else
{
lean_inc(v_v_2142_);
lean_inc(v_k_2141_);
lean_dec(v_l_2134_);
v___x_2144_ = lean_box(0);
v_isShared_2145_ = v_isSharedCheck_2156_;
goto v_resetjp_2143_;
}
v_resetjp_2143_:
{
lean_object* v___x_2146_; lean_object* v___x_2148_; 
v___x_2146_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2135_, 2);
if (v_isShared_2145_ == 0)
{
lean_ctor_set(v___x_2144_, 4, v_r_2135_);
lean_ctor_set(v___x_2144_, 3, v_r_2135_);
lean_ctor_set(v___x_2144_, 2, v_v_2041_);
lean_ctor_set(v___x_2144_, 1, v_k_2040_);
lean_ctor_set(v___x_2144_, 0, v___x_2050_);
v___x_2148_ = v___x_2144_;
goto v_reusejp_2147_;
}
else
{
lean_object* v_reuseFailAlloc_2155_; 
v_reuseFailAlloc_2155_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2155_, 0, v___x_2050_);
lean_ctor_set(v_reuseFailAlloc_2155_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2155_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2155_, 3, v_r_2135_);
lean_ctor_set(v_reuseFailAlloc_2155_, 4, v_r_2135_);
v___x_2148_ = v_reuseFailAlloc_2155_;
goto v_reusejp_2147_;
}
v_reusejp_2147_:
{
lean_object* v___x_2150_; 
lean_inc(v_r_2135_);
if (v_isShared_2140_ == 0)
{
lean_ctor_set(v___x_2139_, 3, v_r_2135_);
lean_ctor_set(v___x_2139_, 0, v___x_2050_);
v___x_2150_ = v___x_2139_;
goto v_reusejp_2149_;
}
else
{
lean_object* v_reuseFailAlloc_2154_; 
v_reuseFailAlloc_2154_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2154_, 0, v___x_2050_);
lean_ctor_set(v_reuseFailAlloc_2154_, 1, v_k_2136_);
lean_ctor_set(v_reuseFailAlloc_2154_, 2, v_v_2137_);
lean_ctor_set(v_reuseFailAlloc_2154_, 3, v_r_2135_);
lean_ctor_set(v_reuseFailAlloc_2154_, 4, v_r_2135_);
v___x_2150_ = v_reuseFailAlloc_2154_;
goto v_reusejp_2149_;
}
v_reusejp_2149_:
{
lean_object* v___x_2152_; 
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v___x_2150_);
lean_ctor_set(v___x_2045_, 3, v___x_2148_);
lean_ctor_set(v___x_2045_, 2, v_v_2142_);
lean_ctor_set(v___x_2045_, 1, v_k_2141_);
lean_ctor_set(v___x_2045_, 0, v___x_2146_);
v___x_2152_ = v___x_2045_;
goto v_reusejp_2151_;
}
else
{
lean_object* v_reuseFailAlloc_2153_; 
v_reuseFailAlloc_2153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2153_, 0, v___x_2146_);
lean_ctor_set(v_reuseFailAlloc_2153_, 1, v_k_2141_);
lean_ctor_set(v_reuseFailAlloc_2153_, 2, v_v_2142_);
lean_ctor_set(v_reuseFailAlloc_2153_, 3, v___x_2148_);
lean_ctor_set(v_reuseFailAlloc_2153_, 4, v___x_2150_);
v___x_2152_ = v_reuseFailAlloc_2153_;
goto v_reusejp_2151_;
}
v_reusejp_2151_:
{
return v___x_2152_;
}
}
}
}
}
}
else
{
lean_object* v_r_2163_; 
v_r_2163_ = lean_ctor_get(v_impl_2049_, 4);
lean_inc(v_r_2163_);
if (!lean_is_scalar(v_r_2163_))
{
lean_object* v_k_2164_; lean_object* v_v_2165_; lean_object* v___x_2167_; uint8_t v_isShared_2168_; uint8_t v_isSharedCheck_2176_; 
v_k_2164_ = lean_ctor_get(v_impl_2049_, 1);
v_v_2165_ = lean_ctor_get(v_impl_2049_, 2);
v_isSharedCheck_2176_ = !lean_is_exclusive(v_impl_2049_);
if (v_isSharedCheck_2176_ == 0)
{
lean_object* v_unused_2177_; lean_object* v_unused_2178_; lean_object* v_unused_2179_; 
v_unused_2177_ = lean_ctor_get(v_impl_2049_, 4);
lean_dec(v_unused_2177_);
v_unused_2178_ = lean_ctor_get(v_impl_2049_, 3);
lean_dec(v_unused_2178_);
v_unused_2179_ = lean_ctor_get(v_impl_2049_, 0);
lean_dec(v_unused_2179_);
v___x_2167_ = v_impl_2049_;
v_isShared_2168_ = v_isSharedCheck_2176_;
goto v_resetjp_2166_;
}
else
{
lean_inc(v_v_2165_);
lean_inc(v_k_2164_);
lean_dec(v_impl_2049_);
v___x_2167_ = lean_box(0);
v_isShared_2168_ = v_isSharedCheck_2176_;
goto v_resetjp_2166_;
}
v_resetjp_2166_:
{
lean_object* v___x_2169_; lean_object* v___x_2171_; 
v___x_2169_ = lean_unsigned_to_nat(3u);
if (v_isShared_2168_ == 0)
{
lean_ctor_set(v___x_2167_, 4, v_l_2134_);
lean_ctor_set(v___x_2167_, 2, v_v_2041_);
lean_ctor_set(v___x_2167_, 1, v_k_2040_);
lean_ctor_set(v___x_2167_, 0, v___x_2050_);
v___x_2171_ = v___x_2167_;
goto v_reusejp_2170_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v___x_2050_);
lean_ctor_set(v_reuseFailAlloc_2175_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2175_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2175_, 3, v_l_2134_);
lean_ctor_set(v_reuseFailAlloc_2175_, 4, v_l_2134_);
v___x_2171_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2170_;
}
v_reusejp_2170_:
{
lean_object* v___x_2173_; 
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v_r_2163_);
lean_ctor_set(v___x_2045_, 3, v___x_2171_);
lean_ctor_set(v___x_2045_, 2, v_v_2165_);
lean_ctor_set(v___x_2045_, 1, v_k_2164_);
lean_ctor_set(v___x_2045_, 0, v___x_2169_);
v___x_2173_ = v___x_2045_;
goto v_reusejp_2172_;
}
else
{
lean_object* v_reuseFailAlloc_2174_; 
v_reuseFailAlloc_2174_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2174_, 0, v___x_2169_);
lean_ctor_set(v_reuseFailAlloc_2174_, 1, v_k_2164_);
lean_ctor_set(v_reuseFailAlloc_2174_, 2, v_v_2165_);
lean_ctor_set(v_reuseFailAlloc_2174_, 3, v___x_2171_);
lean_ctor_set(v_reuseFailAlloc_2174_, 4, v_r_2163_);
v___x_2173_ = v_reuseFailAlloc_2174_;
goto v_reusejp_2172_;
}
v_reusejp_2172_:
{
return v___x_2173_;
}
}
}
}
else
{
lean_object* v___x_2180_; lean_object* v___x_2182_; 
v___x_2180_ = lean_unsigned_to_nat(2u);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v_impl_2049_);
lean_ctor_set(v___x_2045_, 3, v_r_2163_);
lean_ctor_set(v___x_2045_, 0, v___x_2180_);
v___x_2182_ = v___x_2045_;
goto v_reusejp_2181_;
}
else
{
lean_object* v_reuseFailAlloc_2183_; 
v_reuseFailAlloc_2183_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2183_, 0, v___x_2180_);
lean_ctor_set(v_reuseFailAlloc_2183_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2183_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2183_, 3, v_r_2163_);
lean_ctor_set(v_reuseFailAlloc_2183_, 4, v_impl_2049_);
v___x_2182_ = v_reuseFailAlloc_2183_;
goto v_reusejp_2181_;
}
v_reusejp_2181_:
{
return v___x_2182_;
}
}
}
}
}
else
{
lean_object* v___x_2185_; 
lean_dec(v_v_2041_);
lean_dec(v_k_2040_);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 2, v_v_2037_);
lean_ctor_set(v___x_2045_, 1, v_k_2036_);
v___x_2185_ = v___x_2045_;
goto v_reusejp_2184_;
}
else
{
lean_object* v_reuseFailAlloc_2186_; 
v_reuseFailAlloc_2186_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2186_, 0, v_size_2039_);
lean_ctor_set(v_reuseFailAlloc_2186_, 1, v_k_2036_);
lean_ctor_set(v_reuseFailAlloc_2186_, 2, v_v_2037_);
lean_ctor_set(v_reuseFailAlloc_2186_, 3, v_l_2042_);
lean_ctor_set(v_reuseFailAlloc_2186_, 4, v_r_2043_);
v___x_2185_ = v_reuseFailAlloc_2186_;
goto v_reusejp_2184_;
}
v_reusejp_2184_:
{
return v___x_2185_;
}
}
}
else
{
lean_object* v_impl_2187_; lean_object* v___x_2188_; 
lean_dec(v_size_2039_);
v_impl_2187_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_k_2036_, v_v_2037_, v_l_2042_);
v___x_2188_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_2043_))
{
lean_object* v_size_2189_; lean_object* v_size_2190_; lean_object* v_k_2191_; lean_object* v_v_2192_; lean_object* v_l_2193_; lean_object* v_r_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; uint8_t v___x_2197_; 
v_size_2189_ = lean_ctor_get(v_r_2043_, 0);
v_size_2190_ = lean_ctor_get(v_impl_2187_, 0);
v_k_2191_ = lean_ctor_get(v_impl_2187_, 1);
v_v_2192_ = lean_ctor_get(v_impl_2187_, 2);
v_l_2193_ = lean_ctor_get(v_impl_2187_, 3);
v_r_2194_ = lean_ctor_get(v_impl_2187_, 4);
lean_inc(v_r_2194_);
v___x_2195_ = lean_unsigned_to_nat(3u);
v___x_2196_ = lean_nat_mul(v___x_2195_, v_size_2189_);
v___x_2197_ = lean_nat_dec_lt(v___x_2196_, v_size_2190_);
lean_dec(v___x_2196_);
if (v___x_2197_ == 0)
{
lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2201_; 
lean_dec(v_r_2194_);
v___x_2198_ = lean_nat_add(v___x_2188_, v_size_2190_);
v___x_2199_ = lean_nat_add(v___x_2198_, v_size_2189_);
lean_dec(v___x_2198_);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 3, v_impl_2187_);
lean_ctor_set(v___x_2045_, 0, v___x_2199_);
v___x_2201_ = v___x_2045_;
goto v_reusejp_2200_;
}
else
{
lean_object* v_reuseFailAlloc_2202_; 
v_reuseFailAlloc_2202_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2202_, 0, v___x_2199_);
lean_ctor_set(v_reuseFailAlloc_2202_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2202_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2202_, 3, v_impl_2187_);
lean_ctor_set(v_reuseFailAlloc_2202_, 4, v_r_2043_);
v___x_2201_ = v_reuseFailAlloc_2202_;
goto v_reusejp_2200_;
}
v_reusejp_2200_:
{
return v___x_2201_;
}
}
else
{
lean_object* v___x_2204_; uint8_t v_isShared_2205_; uint8_t v_isSharedCheck_2268_; 
lean_inc(v_l_2193_);
lean_inc(v_v_2192_);
lean_inc(v_k_2191_);
lean_inc(v_size_2190_);
v_isSharedCheck_2268_ = !lean_is_exclusive(v_impl_2187_);
if (v_isSharedCheck_2268_ == 0)
{
lean_object* v_unused_2269_; lean_object* v_unused_2270_; lean_object* v_unused_2271_; lean_object* v_unused_2272_; lean_object* v_unused_2273_; 
v_unused_2269_ = lean_ctor_get(v_impl_2187_, 4);
lean_dec(v_unused_2269_);
v_unused_2270_ = lean_ctor_get(v_impl_2187_, 3);
lean_dec(v_unused_2270_);
v_unused_2271_ = lean_ctor_get(v_impl_2187_, 2);
lean_dec(v_unused_2271_);
v_unused_2272_ = lean_ctor_get(v_impl_2187_, 1);
lean_dec(v_unused_2272_);
v_unused_2273_ = lean_ctor_get(v_impl_2187_, 0);
lean_dec(v_unused_2273_);
v___x_2204_ = v_impl_2187_;
v_isShared_2205_ = v_isSharedCheck_2268_;
goto v_resetjp_2203_;
}
else
{
lean_dec(v_impl_2187_);
v___x_2204_ = lean_box(0);
v_isShared_2205_ = v_isSharedCheck_2268_;
goto v_resetjp_2203_;
}
v_resetjp_2203_:
{
lean_object* v_size_2206_; lean_object* v_size_2207_; lean_object* v_k_2208_; lean_object* v_v_2209_; lean_object* v_l_2210_; lean_object* v_r_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; uint8_t v___x_2214_; 
v_size_2206_ = lean_ctor_get(v_l_2193_, 0);
v_size_2207_ = lean_ctor_get(v_r_2194_, 0);
v_k_2208_ = lean_ctor_get(v_r_2194_, 1);
v_v_2209_ = lean_ctor_get(v_r_2194_, 2);
v_l_2210_ = lean_ctor_get(v_r_2194_, 3);
v_r_2211_ = lean_ctor_get(v_r_2194_, 4);
v___x_2212_ = lean_unsigned_to_nat(2u);
v___x_2213_ = lean_nat_mul(v___x_2212_, v_size_2206_);
v___x_2214_ = lean_nat_dec_lt(v_size_2207_, v___x_2213_);
lean_dec(v___x_2213_);
if (v___x_2214_ == 0)
{
lean_object* v___x_2216_; uint8_t v_isShared_2217_; uint8_t v_isSharedCheck_2243_; 
lean_inc(v_r_2211_);
lean_inc(v_l_2210_);
lean_inc(v_v_2209_);
lean_inc(v_k_2208_);
v_isSharedCheck_2243_ = !lean_is_exclusive(v_r_2194_);
if (v_isSharedCheck_2243_ == 0)
{
lean_object* v_unused_2244_; lean_object* v_unused_2245_; lean_object* v_unused_2246_; lean_object* v_unused_2247_; lean_object* v_unused_2248_; 
v_unused_2244_ = lean_ctor_get(v_r_2194_, 4);
lean_dec(v_unused_2244_);
v_unused_2245_ = lean_ctor_get(v_r_2194_, 3);
lean_dec(v_unused_2245_);
v_unused_2246_ = lean_ctor_get(v_r_2194_, 2);
lean_dec(v_unused_2246_);
v_unused_2247_ = lean_ctor_get(v_r_2194_, 1);
lean_dec(v_unused_2247_);
v_unused_2248_ = lean_ctor_get(v_r_2194_, 0);
lean_dec(v_unused_2248_);
v___x_2216_ = v_r_2194_;
v_isShared_2217_ = v_isSharedCheck_2243_;
goto v_resetjp_2215_;
}
else
{
lean_dec(v_r_2194_);
v___x_2216_ = lean_box(0);
v_isShared_2217_ = v_isSharedCheck_2243_;
goto v_resetjp_2215_;
}
v_resetjp_2215_:
{
lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___y_2221_; lean_object* v___y_2222_; lean_object* v___y_2223_; lean_object* v___x_2231_; lean_object* v___y_2233_; 
v___x_2218_ = lean_nat_add(v___x_2188_, v_size_2190_);
lean_dec(v_size_2190_);
v___x_2219_ = lean_nat_add(v___x_2218_, v_size_2189_);
lean_dec(v___x_2218_);
v___x_2231_ = lean_nat_add(v___x_2188_, v_size_2206_);
if (!lean_is_scalar(v_l_2210_))
{
lean_object* v_size_2241_; 
v_size_2241_ = lean_ctor_get(v_l_2210_, 0);
lean_inc(v_size_2241_);
v___y_2233_ = v_size_2241_;
goto v___jp_2232_;
}
else
{
lean_object* v___x_2242_; 
v___x_2242_ = lean_unsigned_to_nat(0u);
v___y_2233_ = v___x_2242_;
goto v___jp_2232_;
}
v___jp_2220_:
{
lean_object* v___x_2224_; lean_object* v___x_2226_; 
v___x_2224_ = lean_nat_add(v___y_2221_, v___y_2223_);
lean_dec(v___y_2223_);
lean_dec(v___y_2221_);
if (v_isShared_2217_ == 0)
{
lean_ctor_set(v___x_2216_, 4, v_r_2043_);
lean_ctor_set(v___x_2216_, 3, v_r_2211_);
lean_ctor_set(v___x_2216_, 2, v_v_2041_);
lean_ctor_set(v___x_2216_, 1, v_k_2040_);
lean_ctor_set(v___x_2216_, 0, v___x_2224_);
v___x_2226_ = v___x_2216_;
goto v_reusejp_2225_;
}
else
{
lean_object* v_reuseFailAlloc_2230_; 
v_reuseFailAlloc_2230_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2230_, 0, v___x_2224_);
lean_ctor_set(v_reuseFailAlloc_2230_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2230_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2230_, 3, v_r_2211_);
lean_ctor_set(v_reuseFailAlloc_2230_, 4, v_r_2043_);
v___x_2226_ = v_reuseFailAlloc_2230_;
goto v_reusejp_2225_;
}
v_reusejp_2225_:
{
lean_object* v___x_2228_; 
if (v_isShared_2205_ == 0)
{
lean_ctor_set(v___x_2204_, 4, v___x_2226_);
lean_ctor_set(v___x_2204_, 3, v___y_2222_);
lean_ctor_set(v___x_2204_, 2, v_v_2209_);
lean_ctor_set(v___x_2204_, 1, v_k_2208_);
lean_ctor_set(v___x_2204_, 0, v___x_2219_);
v___x_2228_ = v___x_2204_;
goto v_reusejp_2227_;
}
else
{
lean_object* v_reuseFailAlloc_2229_; 
v_reuseFailAlloc_2229_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2229_, 0, v___x_2219_);
lean_ctor_set(v_reuseFailAlloc_2229_, 1, v_k_2208_);
lean_ctor_set(v_reuseFailAlloc_2229_, 2, v_v_2209_);
lean_ctor_set(v_reuseFailAlloc_2229_, 3, v___y_2222_);
lean_ctor_set(v_reuseFailAlloc_2229_, 4, v___x_2226_);
v___x_2228_ = v_reuseFailAlloc_2229_;
goto v_reusejp_2227_;
}
v_reusejp_2227_:
{
return v___x_2228_;
}
}
}
v___jp_2232_:
{
lean_object* v___x_2234_; lean_object* v___x_2236_; 
v___x_2234_ = lean_nat_add(v___x_2231_, v___y_2233_);
lean_dec(v___y_2233_);
lean_dec(v___x_2231_);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v_l_2210_);
lean_ctor_set(v___x_2045_, 3, v_l_2193_);
lean_ctor_set(v___x_2045_, 2, v_v_2192_);
lean_ctor_set(v___x_2045_, 1, v_k_2191_);
lean_ctor_set(v___x_2045_, 0, v___x_2234_);
v___x_2236_ = v___x_2045_;
goto v_reusejp_2235_;
}
else
{
lean_object* v_reuseFailAlloc_2240_; 
v_reuseFailAlloc_2240_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2240_, 0, v___x_2234_);
lean_ctor_set(v_reuseFailAlloc_2240_, 1, v_k_2191_);
lean_ctor_set(v_reuseFailAlloc_2240_, 2, v_v_2192_);
lean_ctor_set(v_reuseFailAlloc_2240_, 3, v_l_2193_);
lean_ctor_set(v_reuseFailAlloc_2240_, 4, v_l_2210_);
v___x_2236_ = v_reuseFailAlloc_2240_;
goto v_reusejp_2235_;
}
v_reusejp_2235_:
{
lean_object* v___x_2237_; 
v___x_2237_ = lean_nat_add(v___x_2188_, v_size_2189_);
if (!lean_is_scalar(v_r_2211_))
{
lean_object* v_size_2238_; 
v_size_2238_ = lean_ctor_get(v_r_2211_, 0);
lean_inc(v_size_2238_);
v___y_2221_ = v___x_2237_;
v___y_2222_ = v___x_2236_;
v___y_2223_ = v_size_2238_;
goto v___jp_2220_;
}
else
{
lean_object* v___x_2239_; 
v___x_2239_ = lean_unsigned_to_nat(0u);
v___y_2221_ = v___x_2237_;
v___y_2222_ = v___x_2236_;
v___y_2223_ = v___x_2239_;
goto v___jp_2220_;
}
}
}
}
}
else
{
lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2254_; 
lean_del_object(v___x_2045_);
v___x_2249_ = lean_nat_add(v___x_2188_, v_size_2190_);
lean_dec(v_size_2190_);
v___x_2250_ = lean_nat_add(v___x_2249_, v_size_2189_);
lean_dec(v___x_2249_);
v___x_2251_ = lean_nat_add(v___x_2188_, v_size_2189_);
v___x_2252_ = lean_nat_add(v___x_2251_, v_size_2207_);
lean_dec(v___x_2251_);
lean_inc_ref(v_r_2043_);
if (v_isShared_2205_ == 0)
{
lean_ctor_set(v___x_2204_, 4, v_r_2043_);
lean_ctor_set(v___x_2204_, 3, v_r_2194_);
lean_ctor_set(v___x_2204_, 2, v_v_2041_);
lean_ctor_set(v___x_2204_, 1, v_k_2040_);
lean_ctor_set(v___x_2204_, 0, v___x_2252_);
v___x_2254_ = v___x_2204_;
goto v_reusejp_2253_;
}
else
{
lean_object* v_reuseFailAlloc_2267_; 
v_reuseFailAlloc_2267_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2267_, 0, v___x_2252_);
lean_ctor_set(v_reuseFailAlloc_2267_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2267_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2267_, 3, v_r_2194_);
lean_ctor_set(v_reuseFailAlloc_2267_, 4, v_r_2043_);
v___x_2254_ = v_reuseFailAlloc_2267_;
goto v_reusejp_2253_;
}
v_reusejp_2253_:
{
lean_object* v___x_2256_; uint8_t v_isShared_2257_; uint8_t v_isSharedCheck_2261_; 
v_isSharedCheck_2261_ = !lean_is_exclusive(v_r_2043_);
if (v_isSharedCheck_2261_ == 0)
{
lean_object* v_unused_2262_; lean_object* v_unused_2263_; lean_object* v_unused_2264_; lean_object* v_unused_2265_; lean_object* v_unused_2266_; 
v_unused_2262_ = lean_ctor_get(v_r_2043_, 4);
lean_dec(v_unused_2262_);
v_unused_2263_ = lean_ctor_get(v_r_2043_, 3);
lean_dec(v_unused_2263_);
v_unused_2264_ = lean_ctor_get(v_r_2043_, 2);
lean_dec(v_unused_2264_);
v_unused_2265_ = lean_ctor_get(v_r_2043_, 1);
lean_dec(v_unused_2265_);
v_unused_2266_ = lean_ctor_get(v_r_2043_, 0);
lean_dec(v_unused_2266_);
v___x_2256_ = v_r_2043_;
v_isShared_2257_ = v_isSharedCheck_2261_;
goto v_resetjp_2255_;
}
else
{
lean_dec(v_r_2043_);
v___x_2256_ = lean_box(0);
v_isShared_2257_ = v_isSharedCheck_2261_;
goto v_resetjp_2255_;
}
v_resetjp_2255_:
{
lean_object* v___x_2259_; 
if (v_isShared_2257_ == 0)
{
lean_ctor_set(v___x_2256_, 4, v___x_2254_);
lean_ctor_set(v___x_2256_, 3, v_l_2193_);
lean_ctor_set(v___x_2256_, 2, v_v_2192_);
lean_ctor_set(v___x_2256_, 1, v_k_2191_);
lean_ctor_set(v___x_2256_, 0, v___x_2250_);
v___x_2259_ = v___x_2256_;
goto v_reusejp_2258_;
}
else
{
lean_object* v_reuseFailAlloc_2260_; 
v_reuseFailAlloc_2260_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2260_, 0, v___x_2250_);
lean_ctor_set(v_reuseFailAlloc_2260_, 1, v_k_2191_);
lean_ctor_set(v_reuseFailAlloc_2260_, 2, v_v_2192_);
lean_ctor_set(v_reuseFailAlloc_2260_, 3, v_l_2193_);
lean_ctor_set(v_reuseFailAlloc_2260_, 4, v___x_2254_);
v___x_2259_ = v_reuseFailAlloc_2260_;
goto v_reusejp_2258_;
}
v_reusejp_2258_:
{
return v___x_2259_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_2274_; 
v_l_2274_ = lean_ctor_get(v_impl_2187_, 3);
if (!lean_is_scalar(v_l_2274_))
{
lean_object* v_r_2275_; lean_object* v_k_2276_; lean_object* v_v_2277_; lean_object* v___x_2279_; uint8_t v_isShared_2280_; uint8_t v_isSharedCheck_2288_; 
lean_inc_ref(v_l_2274_);
v_r_2275_ = lean_ctor_get(v_impl_2187_, 4);
v_k_2276_ = lean_ctor_get(v_impl_2187_, 1);
v_v_2277_ = lean_ctor_get(v_impl_2187_, 2);
v_isSharedCheck_2288_ = !lean_is_exclusive(v_impl_2187_);
if (v_isSharedCheck_2288_ == 0)
{
lean_object* v_unused_2289_; lean_object* v_unused_2290_; 
v_unused_2289_ = lean_ctor_get(v_impl_2187_, 3);
lean_dec(v_unused_2289_);
v_unused_2290_ = lean_ctor_get(v_impl_2187_, 0);
lean_dec(v_unused_2290_);
v___x_2279_ = v_impl_2187_;
v_isShared_2280_ = v_isSharedCheck_2288_;
goto v_resetjp_2278_;
}
else
{
lean_inc(v_r_2275_);
lean_inc(v_v_2277_);
lean_inc(v_k_2276_);
lean_dec(v_impl_2187_);
v___x_2279_ = lean_box(0);
v_isShared_2280_ = v_isSharedCheck_2288_;
goto v_resetjp_2278_;
}
v_resetjp_2278_:
{
lean_object* v___x_2281_; lean_object* v___x_2283_; 
v___x_2281_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2275_);
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 3, v_r_2275_);
lean_ctor_set(v___x_2279_, 2, v_v_2041_);
lean_ctor_set(v___x_2279_, 1, v_k_2040_);
lean_ctor_set(v___x_2279_, 0, v___x_2188_);
v___x_2283_ = v___x_2279_;
goto v_reusejp_2282_;
}
else
{
lean_object* v_reuseFailAlloc_2287_; 
v_reuseFailAlloc_2287_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2287_, 0, v___x_2188_);
lean_ctor_set(v_reuseFailAlloc_2287_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2287_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2287_, 3, v_r_2275_);
lean_ctor_set(v_reuseFailAlloc_2287_, 4, v_r_2275_);
v___x_2283_ = v_reuseFailAlloc_2287_;
goto v_reusejp_2282_;
}
v_reusejp_2282_:
{
lean_object* v___x_2285_; 
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v___x_2283_);
lean_ctor_set(v___x_2045_, 3, v_l_2274_);
lean_ctor_set(v___x_2045_, 2, v_v_2277_);
lean_ctor_set(v___x_2045_, 1, v_k_2276_);
lean_ctor_set(v___x_2045_, 0, v___x_2281_);
v___x_2285_ = v___x_2045_;
goto v_reusejp_2284_;
}
else
{
lean_object* v_reuseFailAlloc_2286_; 
v_reuseFailAlloc_2286_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2286_, 0, v___x_2281_);
lean_ctor_set(v_reuseFailAlloc_2286_, 1, v_k_2276_);
lean_ctor_set(v_reuseFailAlloc_2286_, 2, v_v_2277_);
lean_ctor_set(v_reuseFailAlloc_2286_, 3, v_l_2274_);
lean_ctor_set(v_reuseFailAlloc_2286_, 4, v___x_2283_);
v___x_2285_ = v_reuseFailAlloc_2286_;
goto v_reusejp_2284_;
}
v_reusejp_2284_:
{
return v___x_2285_;
}
}
}
}
else
{
lean_object* v_r_2291_; 
v_r_2291_ = lean_ctor_get(v_impl_2187_, 4);
lean_inc(v_r_2291_);
if (!lean_is_scalar(v_r_2291_))
{
lean_object* v_k_2292_; lean_object* v_v_2293_; lean_object* v___x_2295_; uint8_t v_isShared_2296_; uint8_t v_isSharedCheck_2316_; 
lean_inc(v_l_2274_);
v_k_2292_ = lean_ctor_get(v_impl_2187_, 1);
v_v_2293_ = lean_ctor_get(v_impl_2187_, 2);
v_isSharedCheck_2316_ = !lean_is_exclusive(v_impl_2187_);
if (v_isSharedCheck_2316_ == 0)
{
lean_object* v_unused_2317_; lean_object* v_unused_2318_; lean_object* v_unused_2319_; 
v_unused_2317_ = lean_ctor_get(v_impl_2187_, 4);
lean_dec(v_unused_2317_);
v_unused_2318_ = lean_ctor_get(v_impl_2187_, 3);
lean_dec(v_unused_2318_);
v_unused_2319_ = lean_ctor_get(v_impl_2187_, 0);
lean_dec(v_unused_2319_);
v___x_2295_ = v_impl_2187_;
v_isShared_2296_ = v_isSharedCheck_2316_;
goto v_resetjp_2294_;
}
else
{
lean_inc(v_v_2293_);
lean_inc(v_k_2292_);
lean_dec(v_impl_2187_);
v___x_2295_ = lean_box(0);
v_isShared_2296_ = v_isSharedCheck_2316_;
goto v_resetjp_2294_;
}
v_resetjp_2294_:
{
lean_object* v_k_2297_; lean_object* v_v_2298_; lean_object* v___x_2300_; uint8_t v_isShared_2301_; uint8_t v_isSharedCheck_2312_; 
v_k_2297_ = lean_ctor_get(v_r_2291_, 1);
v_v_2298_ = lean_ctor_get(v_r_2291_, 2);
v_isSharedCheck_2312_ = !lean_is_exclusive(v_r_2291_);
if (v_isSharedCheck_2312_ == 0)
{
lean_object* v_unused_2313_; lean_object* v_unused_2314_; lean_object* v_unused_2315_; 
v_unused_2313_ = lean_ctor_get(v_r_2291_, 4);
lean_dec(v_unused_2313_);
v_unused_2314_ = lean_ctor_get(v_r_2291_, 3);
lean_dec(v_unused_2314_);
v_unused_2315_ = lean_ctor_get(v_r_2291_, 0);
lean_dec(v_unused_2315_);
v___x_2300_ = v_r_2291_;
v_isShared_2301_ = v_isSharedCheck_2312_;
goto v_resetjp_2299_;
}
else
{
lean_inc(v_v_2298_);
lean_inc(v_k_2297_);
lean_dec(v_r_2291_);
v___x_2300_ = lean_box(0);
v_isShared_2301_ = v_isSharedCheck_2312_;
goto v_resetjp_2299_;
}
v_resetjp_2299_:
{
lean_object* v___x_2302_; lean_object* v___x_2304_; 
v___x_2302_ = lean_unsigned_to_nat(3u);
if (v_isShared_2301_ == 0)
{
lean_ctor_set(v___x_2300_, 4, v_l_2274_);
lean_ctor_set(v___x_2300_, 3, v_l_2274_);
lean_ctor_set(v___x_2300_, 2, v_v_2293_);
lean_ctor_set(v___x_2300_, 1, v_k_2292_);
lean_ctor_set(v___x_2300_, 0, v___x_2188_);
v___x_2304_ = v___x_2300_;
goto v_reusejp_2303_;
}
else
{
lean_object* v_reuseFailAlloc_2311_; 
v_reuseFailAlloc_2311_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2311_, 0, v___x_2188_);
lean_ctor_set(v_reuseFailAlloc_2311_, 1, v_k_2292_);
lean_ctor_set(v_reuseFailAlloc_2311_, 2, v_v_2293_);
lean_ctor_set(v_reuseFailAlloc_2311_, 3, v_l_2274_);
lean_ctor_set(v_reuseFailAlloc_2311_, 4, v_l_2274_);
v___x_2304_ = v_reuseFailAlloc_2311_;
goto v_reusejp_2303_;
}
v_reusejp_2303_:
{
lean_object* v___x_2306_; 
if (v_isShared_2296_ == 0)
{
lean_ctor_set(v___x_2295_, 4, v_l_2274_);
lean_ctor_set(v___x_2295_, 2, v_v_2041_);
lean_ctor_set(v___x_2295_, 1, v_k_2040_);
lean_ctor_set(v___x_2295_, 0, v___x_2188_);
v___x_2306_ = v___x_2295_;
goto v_reusejp_2305_;
}
else
{
lean_object* v_reuseFailAlloc_2310_; 
v_reuseFailAlloc_2310_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2310_, 0, v___x_2188_);
lean_ctor_set(v_reuseFailAlloc_2310_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2310_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2310_, 3, v_l_2274_);
lean_ctor_set(v_reuseFailAlloc_2310_, 4, v_l_2274_);
v___x_2306_ = v_reuseFailAlloc_2310_;
goto v_reusejp_2305_;
}
v_reusejp_2305_:
{
lean_object* v___x_2308_; 
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v___x_2306_);
lean_ctor_set(v___x_2045_, 3, v___x_2304_);
lean_ctor_set(v___x_2045_, 2, v_v_2298_);
lean_ctor_set(v___x_2045_, 1, v_k_2297_);
lean_ctor_set(v___x_2045_, 0, v___x_2302_);
v___x_2308_ = v___x_2045_;
goto v_reusejp_2307_;
}
else
{
lean_object* v_reuseFailAlloc_2309_; 
v_reuseFailAlloc_2309_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2309_, 0, v___x_2302_);
lean_ctor_set(v_reuseFailAlloc_2309_, 1, v_k_2297_);
lean_ctor_set(v_reuseFailAlloc_2309_, 2, v_v_2298_);
lean_ctor_set(v_reuseFailAlloc_2309_, 3, v___x_2304_);
lean_ctor_set(v_reuseFailAlloc_2309_, 4, v___x_2306_);
v___x_2308_ = v_reuseFailAlloc_2309_;
goto v_reusejp_2307_;
}
v_reusejp_2307_:
{
return v___x_2308_;
}
}
}
}
}
}
else
{
lean_object* v___x_2320_; lean_object* v___x_2322_; 
v___x_2320_ = lean_unsigned_to_nat(2u);
if (v_isShared_2046_ == 0)
{
lean_ctor_set(v___x_2045_, 4, v_r_2291_);
lean_ctor_set(v___x_2045_, 3, v_impl_2187_);
lean_ctor_set(v___x_2045_, 0, v___x_2320_);
v___x_2322_ = v___x_2045_;
goto v_reusejp_2321_;
}
else
{
lean_object* v_reuseFailAlloc_2323_; 
v_reuseFailAlloc_2323_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2323_, 0, v___x_2320_);
lean_ctor_set(v_reuseFailAlloc_2323_, 1, v_k_2040_);
lean_ctor_set(v_reuseFailAlloc_2323_, 2, v_v_2041_);
lean_ctor_set(v_reuseFailAlloc_2323_, 3, v_impl_2187_);
lean_ctor_set(v_reuseFailAlloc_2323_, 4, v_r_2291_);
v___x_2322_ = v_reuseFailAlloc_2323_;
goto v_reusejp_2321_;
}
v_reusejp_2321_:
{
return v___x_2322_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2325_; lean_object* v___x_2326_; 
v___x_2325_ = lean_unsigned_to_nat(1u);
v___x_2326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2326_, 0, v___x_2325_);
lean_ctor_set(v___x_2326_, 1, v_k_2036_);
lean_ctor_set(v___x_2326_, 2, v_v_2037_);
lean_ctor_set(v___x_2326_, 3, v_t_2038_);
lean_ctor_set(v___x_2326_, 4, v_t_2038_);
return v___x_2326_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2(lean_object* v_y_2327_, lean_object* v_x_2328_, size_t v_x_2329_, size_t v_x_2330_){
_start:
{
if (lean_ptr_tag(v_x_2328_) == 0)
{
lean_object* v_cs_2331_; size_t v_j_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; uint8_t v___x_2335_; 
v_cs_2331_ = lean_ctor_get(v_x_2328_, 0);
v_j_2332_ = lean_usize_shift_right(v_x_2329_, v_x_2330_);
v___x_2333_ = lean_usize_to_nat(v_j_2332_);
v___x_2334_ = lean_array_get_size(v_cs_2331_);
v___x_2335_ = lean_nat_dec_lt(v___x_2333_, v___x_2334_);
if (v___x_2335_ == 0)
{
lean_dec(v___x_2333_);
lean_dec(v_y_2327_);
return v_x_2328_;
}
else
{
lean_object* v___x_2337_; uint8_t v_isShared_2338_; uint8_t v_isSharedCheck_2354_; 
lean_inc_ref(v_cs_2331_);
v_isSharedCheck_2354_ = !lean_is_exclusive(v_x_2328_);
if (v_isSharedCheck_2354_ == 0)
{
lean_object* v_unused_2355_; 
v_unused_2355_ = lean_ctor_get(v_x_2328_, 0);
lean_dec(v_unused_2355_);
v___x_2337_ = v_x_2328_;
v_isShared_2338_ = v_isSharedCheck_2354_;
goto v_resetjp_2336_;
}
else
{
lean_dec(v_x_2328_);
v___x_2337_ = lean_box(0);
v_isShared_2338_ = v_isSharedCheck_2354_;
goto v_resetjp_2336_;
}
v_resetjp_2336_:
{
size_t v___x_2339_; size_t v___x_2340_; size_t v___x_2341_; size_t v_i_2342_; size_t v___x_2343_; size_t v_shift_2344_; lean_object* v_xs_2345_; lean_object* v_v_2346_; lean_object* v___x_2347_; lean_object* v_xs_x27_2348_; lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v___x_2352_; 
v___x_2339_ = ((size_t)1ULL);
v___x_2340_ = lean_usize_shift_left(v___x_2339_, v_x_2330_);
v___x_2341_ = lean_usize_sub(v___x_2340_, v___x_2339_);
v_i_2342_ = lean_usize_land(v_x_2329_, v___x_2341_);
v___x_2343_ = ((size_t)5ULL);
v_shift_2344_ = lean_usize_sub(v_x_2330_, v___x_2343_);
v_xs_2345_ = lean_ensure_exclusive_array(v_cs_2331_);
v_v_2346_ = lean_array_fget_borrowed(v_xs_2345_, v___x_2333_);
v___x_2347_ = lean_box(0);
v_xs_x27_2348_ = lean_array_fset_exclusive_no_dec(v_xs_2345_, v___x_2333_, v___x_2347_);
v___x_2349_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2(v_y_2327_, v_v_2346_, v_i_2342_, v_shift_2344_);
v___x_2350_ = lean_array_fset(v_xs_x27_2348_, v___x_2333_, v___x_2349_);
lean_dec(v___x_2333_);
if (v_isShared_2338_ == 0)
{
lean_ctor_set(v___x_2337_, 0, v___x_2350_);
v___x_2352_ = v___x_2337_;
goto v_reusejp_2351_;
}
else
{
lean_object* v_reuseFailAlloc_2353_; 
v_reuseFailAlloc_2353_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2353_, 0, v___x_2350_);
v___x_2352_ = v_reuseFailAlloc_2353_;
goto v_reusejp_2351_;
}
v_reusejp_2351_:
{
return v___x_2352_;
}
}
}
}
else
{
lean_object* v_vs_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; uint8_t v___x_2359_; 
v_vs_2356_ = lean_ctor_get(v_x_2328_, 0);
v___x_2357_ = lean_usize_to_nat(v_x_2329_);
v___x_2358_ = lean_array_get_size(v_vs_2356_);
v___x_2359_ = lean_nat_dec_lt(v___x_2357_, v___x_2358_);
if (v___x_2359_ == 0)
{
lean_dec(v___x_2357_);
lean_dec(v_y_2327_);
return v_x_2328_;
}
else
{
lean_object* v___x_2361_; uint8_t v_isShared_2362_; uint8_t v_isSharedCheck_2375_; 
lean_inc_ref(v_vs_2356_);
v_isSharedCheck_2375_ = !lean_is_exclusive(v_x_2328_);
if (v_isSharedCheck_2375_ == 0)
{
lean_object* v_unused_2376_; 
v_unused_2376_ = lean_ctor_get(v_x_2328_, 0);
lean_dec(v_unused_2376_);
v___x_2361_ = v_x_2328_;
v_isShared_2362_ = v_isSharedCheck_2375_;
goto v_resetjp_2360_;
}
else
{
lean_dec(v_x_2328_);
v___x_2361_ = lean_box(0);
v_isShared_2362_ = v_isSharedCheck_2375_;
goto v_resetjp_2360_;
}
v_resetjp_2360_:
{
lean_object* v_xs_2363_; lean_object* v_v_2364_; lean_object* v___x_2365_; lean_object* v_xs_x27_2366_; lean_object* v___y_2368_; uint8_t v___x_2373_; 
v_xs_2363_ = lean_ensure_exclusive_array(v_vs_2356_);
v_v_2364_ = lean_array_fget_borrowed(v_xs_2363_, v___x_2357_);
v___x_2365_ = lean_box(0);
v_xs_x27_2366_ = lean_array_fset_exclusive_no_dec(v_xs_2363_, v___x_2357_, v___x_2365_);
v___x_2373_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_y_2327_, v_v_2364_);
if (v___x_2373_ == 0)
{
lean_object* v___x_2374_; 
v___x_2374_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_y_2327_, v___x_2365_, v_v_2364_);
v___y_2368_ = v___x_2374_;
goto v___jp_2367_;
}
else
{
lean_dec(v_y_2327_);
v___y_2368_ = v_v_2364_;
goto v___jp_2367_;
}
v___jp_2367_:
{
lean_object* v___x_2369_; lean_object* v___x_2371_; 
v___x_2369_ = lean_array_fset(v_xs_x27_2366_, v___x_2357_, v___y_2368_);
lean_dec(v___x_2357_);
if (v_isShared_2362_ == 0)
{
lean_ctor_set(v___x_2361_, 0, v___x_2369_);
v___x_2371_ = v___x_2361_;
goto v_reusejp_2370_;
}
else
{
lean_object* v_reuseFailAlloc_2372_; 
v_reuseFailAlloc_2372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2372_, 0, v___x_2369_);
v___x_2371_ = v_reuseFailAlloc_2372_;
goto v_reusejp_2370_;
}
v_reusejp_2370_:
{
return v___x_2371_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2___boxed(lean_object* v_y_2377_, lean_object* v_x_2378_, lean_object* v_x_2379_, lean_object* v_x_2380_){
_start:
{
size_t v_x_4870__boxed_2381_; size_t v_x_4871__boxed_2382_; lean_object* v_res_2383_; 
v_x_4870__boxed_2381_ = lean_unbox_usize(v_x_2379_);
lean_dec(v_x_2379_);
v_x_4871__boxed_2382_ = lean_unbox_usize(v_x_2380_);
lean_dec(v_x_2380_);
v_res_2383_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2(v_y_2377_, v_x_2378_, v_x_4870__boxed_2381_, v_x_4871__boxed_2382_);
return v_res_2383_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2(lean_object* v_y_2384_, lean_object* v_t_2385_, lean_object* v_i_2386_){
_start:
{
lean_object* v_root_2387_; lean_object* v_tail_2388_; lean_object* v_size_2389_; size_t v_shift_2390_; lean_object* v_tailOff_2391_; lean_object* v___x_2393_; uint8_t v_isShared_2394_; uint8_t v_isSharedCheck_2419_; 
v_root_2387_ = lean_ctor_get(v_t_2385_, 0);
v_tail_2388_ = lean_ctor_get(v_t_2385_, 1);
v_size_2389_ = lean_ctor_get(v_t_2385_, 2);
v_shift_2390_ = lean_ctor_get_usize(v_t_2385_, 4);
v_tailOff_2391_ = lean_ctor_get(v_t_2385_, 3);
v_isSharedCheck_2419_ = !lean_is_exclusive(v_t_2385_);
if (v_isSharedCheck_2419_ == 0)
{
v___x_2393_ = v_t_2385_;
v_isShared_2394_ = v_isSharedCheck_2419_;
goto v_resetjp_2392_;
}
else
{
lean_inc(v_tailOff_2391_);
lean_inc(v_size_2389_);
lean_inc(v_tail_2388_);
lean_inc(v_root_2387_);
lean_dec(v_t_2385_);
v___x_2393_ = lean_box(0);
v_isShared_2394_ = v_isSharedCheck_2419_;
goto v_resetjp_2392_;
}
v_resetjp_2392_:
{
uint8_t v___x_2395_; 
v___x_2395_ = lean_nat_dec_le(v_tailOff_2391_, v_i_2386_);
if (v___x_2395_ == 0)
{
size_t v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2399_; 
v___x_2396_ = lean_usize_of_nat(v_i_2386_);
v___x_2397_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2(v_y_2384_, v_root_2387_, v___x_2396_, v_shift_2390_);
if (v_isShared_2394_ == 0)
{
lean_ctor_set(v___x_2393_, 0, v___x_2397_);
v___x_2399_ = v___x_2393_;
goto v_reusejp_2398_;
}
else
{
lean_object* v_reuseFailAlloc_2400_; 
v_reuseFailAlloc_2400_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2400_, 0, v___x_2397_);
lean_ctor_set(v_reuseFailAlloc_2400_, 1, v_tail_2388_);
lean_ctor_set(v_reuseFailAlloc_2400_, 2, v_size_2389_);
lean_ctor_set(v_reuseFailAlloc_2400_, 3, v_tailOff_2391_);
lean_ctor_set_usize(v_reuseFailAlloc_2400_, 4, v_shift_2390_);
v___x_2399_ = v_reuseFailAlloc_2400_;
goto v_reusejp_2398_;
}
v_reusejp_2398_:
{
return v___x_2399_;
}
}
else
{
lean_object* v___x_2401_; lean_object* v___x_2402_; uint8_t v___x_2403_; 
v___x_2401_ = lean_nat_sub(v_i_2386_, v_tailOff_2391_);
v___x_2402_ = lean_array_get_size(v_tail_2388_);
v___x_2403_ = lean_nat_dec_lt(v___x_2401_, v___x_2402_);
if (v___x_2403_ == 0)
{
lean_object* v___x_2405_; 
lean_dec(v___x_2401_);
lean_dec(v_y_2384_);
if (v_isShared_2394_ == 0)
{
v___x_2405_ = v___x_2393_;
goto v_reusejp_2404_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v_root_2387_);
lean_ctor_set(v_reuseFailAlloc_2406_, 1, v_tail_2388_);
lean_ctor_set(v_reuseFailAlloc_2406_, 2, v_size_2389_);
lean_ctor_set(v_reuseFailAlloc_2406_, 3, v_tailOff_2391_);
lean_ctor_set_usize(v_reuseFailAlloc_2406_, 4, v_shift_2390_);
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
lean_object* v_xs_2407_; lean_object* v_v_2408_; lean_object* v___x_2409_; lean_object* v_xs_x27_2410_; lean_object* v___y_2412_; uint8_t v___x_2417_; 
v_xs_2407_ = lean_ensure_exclusive_array(v_tail_2388_);
v_v_2408_ = lean_array_fget_borrowed(v_xs_2407_, v___x_2401_);
v___x_2409_ = lean_box(0);
v_xs_x27_2410_ = lean_array_fset_exclusive_no_dec(v_xs_2407_, v___x_2401_, v___x_2409_);
v___x_2417_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_y_2384_, v_v_2408_);
if (v___x_2417_ == 0)
{
lean_object* v___x_2418_; 
v___x_2418_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_y_2384_, v___x_2409_, v_v_2408_);
v___y_2412_ = v___x_2418_;
goto v___jp_2411_;
}
else
{
lean_dec(v_y_2384_);
v___y_2412_ = v_v_2408_;
goto v___jp_2411_;
}
v___jp_2411_:
{
lean_object* v___x_2413_; lean_object* v___x_2415_; 
v___x_2413_ = lean_array_fset(v_xs_x27_2410_, v___x_2401_, v___y_2412_);
lean_dec(v___x_2401_);
if (v_isShared_2394_ == 0)
{
lean_ctor_set(v___x_2393_, 1, v___x_2413_);
v___x_2415_ = v___x_2393_;
goto v_reusejp_2414_;
}
else
{
lean_object* v_reuseFailAlloc_2416_; 
v_reuseFailAlloc_2416_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2416_, 0, v_root_2387_);
lean_ctor_set(v_reuseFailAlloc_2416_, 1, v___x_2413_);
lean_ctor_set(v_reuseFailAlloc_2416_, 2, v_size_2389_);
lean_ctor_set(v_reuseFailAlloc_2416_, 3, v_tailOff_2391_);
lean_ctor_set_usize(v_reuseFailAlloc_2416_, 4, v_shift_2390_);
v___x_2415_ = v_reuseFailAlloc_2416_;
goto v_reusejp_2414_;
}
v_reusejp_2414_:
{
return v___x_2415_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2___boxed(lean_object* v_y_2420_, lean_object* v_t_2421_, lean_object* v_i_2422_){
_start:
{
lean_object* v_res_2423_; 
v_res_2423_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2(v_y_2420_, v_t_2421_, v_i_2422_);
lean_dec(v_i_2422_);
return v_res_2423_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0(lean_object* v_a_2424_, lean_object* v_y_2425_, lean_object* v_x_2426_, lean_object* v_s_2427_){
_start:
{
lean_object* v_structs_2428_; lean_object* v_typeIdOf_2429_; lean_object* v_exprToStructId_2430_; lean_object* v_exprToStructIdEntries_2431_; lean_object* v_forbiddenNatModules_2432_; lean_object* v_natStructs_2433_; lean_object* v_natTypeIdOf_2434_; lean_object* v_exprToNatStructId_2435_; lean_object* v___x_2436_; uint8_t v___x_2437_; 
v_structs_2428_ = lean_ctor_get(v_s_2427_, 0);
v_typeIdOf_2429_ = lean_ctor_get(v_s_2427_, 1);
v_exprToStructId_2430_ = lean_ctor_get(v_s_2427_, 2);
v_exprToStructIdEntries_2431_ = lean_ctor_get(v_s_2427_, 3);
v_forbiddenNatModules_2432_ = lean_ctor_get(v_s_2427_, 4);
v_natStructs_2433_ = lean_ctor_get(v_s_2427_, 5);
v_natTypeIdOf_2434_ = lean_ctor_get(v_s_2427_, 6);
v_exprToNatStructId_2435_ = lean_ctor_get(v_s_2427_, 7);
v___x_2436_ = lean_array_get_size(v_structs_2428_);
v___x_2437_ = lean_nat_dec_lt(v_a_2424_, v___x_2436_);
if (v___x_2437_ == 0)
{
lean_dec(v_y_2425_);
return v_s_2427_;
}
else
{
lean_object* v___x_2439_; uint8_t v_isShared_2440_; uint8_t v_isSharedCheck_2499_; 
lean_inc_ref(v_exprToNatStructId_2435_);
lean_inc_ref(v_natTypeIdOf_2434_);
lean_inc_ref(v_natStructs_2433_);
lean_inc_ref(v_forbiddenNatModules_2432_);
lean_inc_ref(v_exprToStructIdEntries_2431_);
lean_inc_ref(v_exprToStructId_2430_);
lean_inc_ref(v_typeIdOf_2429_);
lean_inc_ref(v_structs_2428_);
v_isSharedCheck_2499_ = !lean_is_exclusive(v_s_2427_);
if (v_isSharedCheck_2499_ == 0)
{
lean_object* v_unused_2500_; lean_object* v_unused_2501_; lean_object* v_unused_2502_; lean_object* v_unused_2503_; lean_object* v_unused_2504_; lean_object* v_unused_2505_; lean_object* v_unused_2506_; lean_object* v_unused_2507_; 
v_unused_2500_ = lean_ctor_get(v_s_2427_, 7);
lean_dec(v_unused_2500_);
v_unused_2501_ = lean_ctor_get(v_s_2427_, 6);
lean_dec(v_unused_2501_);
v_unused_2502_ = lean_ctor_get(v_s_2427_, 5);
lean_dec(v_unused_2502_);
v_unused_2503_ = lean_ctor_get(v_s_2427_, 4);
lean_dec(v_unused_2503_);
v_unused_2504_ = lean_ctor_get(v_s_2427_, 3);
lean_dec(v_unused_2504_);
v_unused_2505_ = lean_ctor_get(v_s_2427_, 2);
lean_dec(v_unused_2505_);
v_unused_2506_ = lean_ctor_get(v_s_2427_, 1);
lean_dec(v_unused_2506_);
v_unused_2507_ = lean_ctor_get(v_s_2427_, 0);
lean_dec(v_unused_2507_);
v___x_2439_ = v_s_2427_;
v_isShared_2440_ = v_isSharedCheck_2499_;
goto v_resetjp_2438_;
}
else
{
lean_dec(v_s_2427_);
v___x_2439_ = lean_box(0);
v_isShared_2440_ = v_isSharedCheck_2499_;
goto v_resetjp_2438_;
}
v_resetjp_2438_:
{
lean_object* v_v_2441_; lean_object* v_id_2442_; lean_object* v_ringId_x3f_2443_; lean_object* v_type_2444_; lean_object* v_u_2445_; lean_object* v_intModuleInst_2446_; lean_object* v_leInst_x3f_2447_; lean_object* v_ltInst_x3f_2448_; lean_object* v_lawfulOrderLTInst_x3f_2449_; lean_object* v_isPreorderInst_x3f_2450_; lean_object* v_orderedAddInst_x3f_2451_; lean_object* v_isLinearInst_x3f_2452_; lean_object* v_noNatDivInst_x3f_2453_; lean_object* v_ringInst_x3f_2454_; lean_object* v_commRingInst_x3f_2455_; lean_object* v_orderedRingInst_x3f_2456_; lean_object* v_fieldInst_x3f_2457_; lean_object* v_charInst_x3f_2458_; lean_object* v_zero_2459_; lean_object* v_ofNatZero_2460_; lean_object* v_one_x3f_2461_; lean_object* v_leFn_x3f_2462_; lean_object* v_ltFn_x3f_2463_; lean_object* v_addFn_2464_; lean_object* v_zsmulFn_2465_; lean_object* v_nsmulFn_2466_; lean_object* v_zsmulFn_x3f_2467_; lean_object* v_nsmulFn_x3f_2468_; lean_object* v_homomulFn_x3f_2469_; lean_object* v_subFn_2470_; lean_object* v_negFn_2471_; lean_object* v_vars_2472_; lean_object* v_varMap_2473_; lean_object* v_lowers_2474_; lean_object* v_uppers_2475_; lean_object* v_diseqs_2476_; lean_object* v_assignment_2477_; uint8_t v_caseSplits_2478_; lean_object* v_conflict_x3f_2479_; lean_object* v_diseqSplits_2480_; lean_object* v_elimEqs_2481_; lean_object* v_elimStack_2482_; lean_object* v_occurs_2483_; lean_object* v_ignored_2484_; lean_object* v___x_2486_; uint8_t v_isShared_2487_; uint8_t v_isSharedCheck_2498_; 
v_v_2441_ = lean_array_fget(v_structs_2428_, v_a_2424_);
v_id_2442_ = lean_ctor_get(v_v_2441_, 0);
v_ringId_x3f_2443_ = lean_ctor_get(v_v_2441_, 1);
v_type_2444_ = lean_ctor_get(v_v_2441_, 2);
v_u_2445_ = lean_ctor_get(v_v_2441_, 3);
v_intModuleInst_2446_ = lean_ctor_get(v_v_2441_, 4);
v_leInst_x3f_2447_ = lean_ctor_get(v_v_2441_, 5);
v_ltInst_x3f_2448_ = lean_ctor_get(v_v_2441_, 6);
v_lawfulOrderLTInst_x3f_2449_ = lean_ctor_get(v_v_2441_, 7);
v_isPreorderInst_x3f_2450_ = lean_ctor_get(v_v_2441_, 8);
v_orderedAddInst_x3f_2451_ = lean_ctor_get(v_v_2441_, 9);
v_isLinearInst_x3f_2452_ = lean_ctor_get(v_v_2441_, 10);
v_noNatDivInst_x3f_2453_ = lean_ctor_get(v_v_2441_, 11);
v_ringInst_x3f_2454_ = lean_ctor_get(v_v_2441_, 12);
v_commRingInst_x3f_2455_ = lean_ctor_get(v_v_2441_, 13);
v_orderedRingInst_x3f_2456_ = lean_ctor_get(v_v_2441_, 14);
v_fieldInst_x3f_2457_ = lean_ctor_get(v_v_2441_, 15);
v_charInst_x3f_2458_ = lean_ctor_get(v_v_2441_, 16);
v_zero_2459_ = lean_ctor_get(v_v_2441_, 17);
v_ofNatZero_2460_ = lean_ctor_get(v_v_2441_, 18);
v_one_x3f_2461_ = lean_ctor_get(v_v_2441_, 19);
v_leFn_x3f_2462_ = lean_ctor_get(v_v_2441_, 20);
v_ltFn_x3f_2463_ = lean_ctor_get(v_v_2441_, 21);
v_addFn_2464_ = lean_ctor_get(v_v_2441_, 22);
v_zsmulFn_2465_ = lean_ctor_get(v_v_2441_, 23);
v_nsmulFn_2466_ = lean_ctor_get(v_v_2441_, 24);
v_zsmulFn_x3f_2467_ = lean_ctor_get(v_v_2441_, 25);
v_nsmulFn_x3f_2468_ = lean_ctor_get(v_v_2441_, 26);
v_homomulFn_x3f_2469_ = lean_ctor_get(v_v_2441_, 27);
v_subFn_2470_ = lean_ctor_get(v_v_2441_, 28);
v_negFn_2471_ = lean_ctor_get(v_v_2441_, 29);
v_vars_2472_ = lean_ctor_get(v_v_2441_, 30);
v_varMap_2473_ = lean_ctor_get(v_v_2441_, 31);
v_lowers_2474_ = lean_ctor_get(v_v_2441_, 32);
v_uppers_2475_ = lean_ctor_get(v_v_2441_, 33);
v_diseqs_2476_ = lean_ctor_get(v_v_2441_, 34);
v_assignment_2477_ = lean_ctor_get(v_v_2441_, 35);
v_caseSplits_2478_ = lean_ctor_get_uint8(v_v_2441_, sizeof(void*)*42);
v_conflict_x3f_2479_ = lean_ctor_get(v_v_2441_, 36);
v_diseqSplits_2480_ = lean_ctor_get(v_v_2441_, 37);
v_elimEqs_2481_ = lean_ctor_get(v_v_2441_, 38);
v_elimStack_2482_ = lean_ctor_get(v_v_2441_, 39);
v_occurs_2483_ = lean_ctor_get(v_v_2441_, 40);
v_ignored_2484_ = lean_ctor_get(v_v_2441_, 41);
v_isSharedCheck_2498_ = !lean_is_exclusive(v_v_2441_);
if (v_isSharedCheck_2498_ == 0)
{
v___x_2486_ = v_v_2441_;
v_isShared_2487_ = v_isSharedCheck_2498_;
goto v_resetjp_2485_;
}
else
{
lean_inc(v_ignored_2484_);
lean_inc(v_occurs_2483_);
lean_inc(v_elimStack_2482_);
lean_inc(v_elimEqs_2481_);
lean_inc(v_diseqSplits_2480_);
lean_inc(v_conflict_x3f_2479_);
lean_inc(v_assignment_2477_);
lean_inc(v_diseqs_2476_);
lean_inc(v_uppers_2475_);
lean_inc(v_lowers_2474_);
lean_inc(v_varMap_2473_);
lean_inc(v_vars_2472_);
lean_inc(v_negFn_2471_);
lean_inc(v_subFn_2470_);
lean_inc(v_homomulFn_x3f_2469_);
lean_inc(v_nsmulFn_x3f_2468_);
lean_inc(v_zsmulFn_x3f_2467_);
lean_inc(v_nsmulFn_2466_);
lean_inc(v_zsmulFn_2465_);
lean_inc(v_addFn_2464_);
lean_inc(v_ltFn_x3f_2463_);
lean_inc(v_leFn_x3f_2462_);
lean_inc(v_one_x3f_2461_);
lean_inc(v_ofNatZero_2460_);
lean_inc(v_zero_2459_);
lean_inc(v_charInst_x3f_2458_);
lean_inc(v_fieldInst_x3f_2457_);
lean_inc(v_orderedRingInst_x3f_2456_);
lean_inc(v_commRingInst_x3f_2455_);
lean_inc(v_ringInst_x3f_2454_);
lean_inc(v_noNatDivInst_x3f_2453_);
lean_inc(v_isLinearInst_x3f_2452_);
lean_inc(v_orderedAddInst_x3f_2451_);
lean_inc(v_isPreorderInst_x3f_2450_);
lean_inc(v_lawfulOrderLTInst_x3f_2449_);
lean_inc(v_ltInst_x3f_2448_);
lean_inc(v_leInst_x3f_2447_);
lean_inc(v_intModuleInst_2446_);
lean_inc(v_u_2445_);
lean_inc(v_type_2444_);
lean_inc(v_ringId_x3f_2443_);
lean_inc(v_id_2442_);
lean_dec(v_v_2441_);
v___x_2486_ = lean_box(0);
v_isShared_2487_ = v_isSharedCheck_2498_;
goto v_resetjp_2485_;
}
v_resetjp_2485_:
{
lean_object* v___x_2488_; lean_object* v_xs_x27_2489_; lean_object* v___x_2490_; lean_object* v___x_2492_; 
v___x_2488_ = lean_box(0);
v_xs_x27_2489_ = lean_array_fset(v_structs_2428_, v_a_2424_, v___x_2488_);
v___x_2490_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2(v_y_2425_, v_occurs_2483_, v_x_2426_);
if (v_isShared_2487_ == 0)
{
lean_ctor_set(v___x_2486_, 40, v___x_2490_);
v___x_2492_ = v___x_2486_;
goto v_reusejp_2491_;
}
else
{
lean_object* v_reuseFailAlloc_2497_; 
v_reuseFailAlloc_2497_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_2497_, 0, v_id_2442_);
lean_ctor_set(v_reuseFailAlloc_2497_, 1, v_ringId_x3f_2443_);
lean_ctor_set(v_reuseFailAlloc_2497_, 2, v_type_2444_);
lean_ctor_set(v_reuseFailAlloc_2497_, 3, v_u_2445_);
lean_ctor_set(v_reuseFailAlloc_2497_, 4, v_intModuleInst_2446_);
lean_ctor_set(v_reuseFailAlloc_2497_, 5, v_leInst_x3f_2447_);
lean_ctor_set(v_reuseFailAlloc_2497_, 6, v_ltInst_x3f_2448_);
lean_ctor_set(v_reuseFailAlloc_2497_, 7, v_lawfulOrderLTInst_x3f_2449_);
lean_ctor_set(v_reuseFailAlloc_2497_, 8, v_isPreorderInst_x3f_2450_);
lean_ctor_set(v_reuseFailAlloc_2497_, 9, v_orderedAddInst_x3f_2451_);
lean_ctor_set(v_reuseFailAlloc_2497_, 10, v_isLinearInst_x3f_2452_);
lean_ctor_set(v_reuseFailAlloc_2497_, 11, v_noNatDivInst_x3f_2453_);
lean_ctor_set(v_reuseFailAlloc_2497_, 12, v_ringInst_x3f_2454_);
lean_ctor_set(v_reuseFailAlloc_2497_, 13, v_commRingInst_x3f_2455_);
lean_ctor_set(v_reuseFailAlloc_2497_, 14, v_orderedRingInst_x3f_2456_);
lean_ctor_set(v_reuseFailAlloc_2497_, 15, v_fieldInst_x3f_2457_);
lean_ctor_set(v_reuseFailAlloc_2497_, 16, v_charInst_x3f_2458_);
lean_ctor_set(v_reuseFailAlloc_2497_, 17, v_zero_2459_);
lean_ctor_set(v_reuseFailAlloc_2497_, 18, v_ofNatZero_2460_);
lean_ctor_set(v_reuseFailAlloc_2497_, 19, v_one_x3f_2461_);
lean_ctor_set(v_reuseFailAlloc_2497_, 20, v_leFn_x3f_2462_);
lean_ctor_set(v_reuseFailAlloc_2497_, 21, v_ltFn_x3f_2463_);
lean_ctor_set(v_reuseFailAlloc_2497_, 22, v_addFn_2464_);
lean_ctor_set(v_reuseFailAlloc_2497_, 23, v_zsmulFn_2465_);
lean_ctor_set(v_reuseFailAlloc_2497_, 24, v_nsmulFn_2466_);
lean_ctor_set(v_reuseFailAlloc_2497_, 25, v_zsmulFn_x3f_2467_);
lean_ctor_set(v_reuseFailAlloc_2497_, 26, v_nsmulFn_x3f_2468_);
lean_ctor_set(v_reuseFailAlloc_2497_, 27, v_homomulFn_x3f_2469_);
lean_ctor_set(v_reuseFailAlloc_2497_, 28, v_subFn_2470_);
lean_ctor_set(v_reuseFailAlloc_2497_, 29, v_negFn_2471_);
lean_ctor_set(v_reuseFailAlloc_2497_, 30, v_vars_2472_);
lean_ctor_set(v_reuseFailAlloc_2497_, 31, v_varMap_2473_);
lean_ctor_set(v_reuseFailAlloc_2497_, 32, v_lowers_2474_);
lean_ctor_set(v_reuseFailAlloc_2497_, 33, v_uppers_2475_);
lean_ctor_set(v_reuseFailAlloc_2497_, 34, v_diseqs_2476_);
lean_ctor_set(v_reuseFailAlloc_2497_, 35, v_assignment_2477_);
lean_ctor_set(v_reuseFailAlloc_2497_, 36, v_conflict_x3f_2479_);
lean_ctor_set(v_reuseFailAlloc_2497_, 37, v_diseqSplits_2480_);
lean_ctor_set(v_reuseFailAlloc_2497_, 38, v_elimEqs_2481_);
lean_ctor_set(v_reuseFailAlloc_2497_, 39, v_elimStack_2482_);
lean_ctor_set(v_reuseFailAlloc_2497_, 40, v___x_2490_);
lean_ctor_set(v_reuseFailAlloc_2497_, 41, v_ignored_2484_);
lean_ctor_set_uint8(v_reuseFailAlloc_2497_, sizeof(void*)*42, v_caseSplits_2478_);
v___x_2492_ = v_reuseFailAlloc_2497_;
goto v_reusejp_2491_;
}
v_reusejp_2491_:
{
lean_object* v___x_2493_; lean_object* v___x_2495_; 
v___x_2493_ = lean_array_fset(v_xs_x27_2489_, v_a_2424_, v___x_2492_);
if (v_isShared_2440_ == 0)
{
lean_ctor_set(v___x_2439_, 0, v___x_2493_);
v___x_2495_ = v___x_2439_;
goto v_reusejp_2494_;
}
else
{
lean_object* v_reuseFailAlloc_2496_; 
v_reuseFailAlloc_2496_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2496_, 0, v___x_2493_);
lean_ctor_set(v_reuseFailAlloc_2496_, 1, v_typeIdOf_2429_);
lean_ctor_set(v_reuseFailAlloc_2496_, 2, v_exprToStructId_2430_);
lean_ctor_set(v_reuseFailAlloc_2496_, 3, v_exprToStructIdEntries_2431_);
lean_ctor_set(v_reuseFailAlloc_2496_, 4, v_forbiddenNatModules_2432_);
lean_ctor_set(v_reuseFailAlloc_2496_, 5, v_natStructs_2433_);
lean_ctor_set(v_reuseFailAlloc_2496_, 6, v_natTypeIdOf_2434_);
lean_ctor_set(v_reuseFailAlloc_2496_, 7, v_exprToNatStructId_2435_);
v___x_2495_ = v_reuseFailAlloc_2496_;
goto v_reusejp_2494_;
}
v_reusejp_2494_:
{
return v___x_2495_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0___boxed(lean_object* v_a_2508_, lean_object* v_y_2509_, lean_object* v_x_2510_, lean_object* v_s_2511_){
_start:
{
lean_object* v_res_2512_; 
v_res_2512_ = l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0(v_a_2508_, v_y_2509_, v_x_2510_, v_s_2511_);
lean_dec(v_x_2510_);
lean_dec(v_a_2508_);
return v_res_2512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc(lean_object* v_x_2513_, lean_object* v_y_2514_, lean_object* v_a_2515_, lean_object* v_a_2516_, lean_object* v_a_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_, lean_object* v_a_2521_, lean_object* v_a_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_, lean_object* v_a_2525_){
_start:
{
lean_object* v___f_2527_; lean_object* v___x_2528_; 
lean_inc(v_x_2513_);
lean_inc(v_y_2514_);
lean_inc(v_a_2515_);
v___f_2527_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2527_, 0, v_a_2515_);
lean_closure_set(v___f_2527_, 1, v_y_2514_);
lean_closure_set(v___f_2527_, 2, v_x_2513_);
v___x_2528_ = l_Lean_Meta_Grind_Arith_Linear_getOccursOf(v_x_2513_, v_a_2515_, v_a_2516_, v_a_2517_, v_a_2518_, v_a_2519_, v_a_2520_, v_a_2521_, v_a_2522_, v_a_2523_, v_a_2524_, v_a_2525_);
lean_dec(v_x_2513_);
if (lean_ptr_tag(v___x_2528_) == 0)
{
lean_object* v_a_2529_; lean_object* v___x_2531_; uint8_t v_isShared_2532_; uint8_t v_isSharedCheck_2540_; 
v_a_2529_ = lean_ctor_get(v___x_2528_, 0);
v_isSharedCheck_2540_ = !lean_is_exclusive(v___x_2528_);
if (v_isSharedCheck_2540_ == 0)
{
v___x_2531_ = v___x_2528_;
v_isShared_2532_ = v_isSharedCheck_2540_;
goto v_resetjp_2530_;
}
else
{
lean_inc(v_a_2529_);
lean_dec(v___x_2528_);
v___x_2531_ = lean_box(0);
v_isShared_2532_ = v_isSharedCheck_2540_;
goto v_resetjp_2530_;
}
v_resetjp_2530_:
{
uint8_t v___x_2533_; 
v___x_2533_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_y_2514_, v_a_2529_);
lean_dec(v_a_2529_);
lean_dec(v_y_2514_);
if (v___x_2533_ == 0)
{
lean_object* v___x_2534_; lean_object* v___x_2535_; 
lean_del_object(v___x_2531_);
v___x_2534_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
v___x_2535_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2534_, v___f_2527_, v_a_2516_);
return v___x_2535_;
}
else
{
lean_object* v___x_2536_; lean_object* v___x_2538_; 
lean_dec_ref(v___f_2527_);
v___x_2536_ = lean_box(0);
if (v_isShared_2532_ == 0)
{
lean_ctor_set(v___x_2531_, 0, v___x_2536_);
v___x_2538_ = v___x_2531_;
goto v_reusejp_2537_;
}
else
{
lean_object* v_reuseFailAlloc_2539_; 
v_reuseFailAlloc_2539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2539_, 0, v___x_2536_);
v___x_2538_ = v_reuseFailAlloc_2539_;
goto v_reusejp_2537_;
}
v_reusejp_2537_:
{
return v___x_2538_;
}
}
}
}
else
{
lean_object* v_a_2541_; lean_object* v___x_2543_; uint8_t v_isShared_2544_; uint8_t v_isSharedCheck_2548_; 
lean_dec_ref(v___f_2527_);
lean_dec(v_y_2514_);
v_a_2541_ = lean_ctor_get(v___x_2528_, 0);
v_isSharedCheck_2548_ = !lean_is_exclusive(v___x_2528_);
if (v_isSharedCheck_2548_ == 0)
{
v___x_2543_ = v___x_2528_;
v_isShared_2544_ = v_isSharedCheck_2548_;
goto v_resetjp_2542_;
}
else
{
lean_inc(v_a_2541_);
lean_dec(v___x_2528_);
v___x_2543_ = lean_box(0);
v_isShared_2544_ = v_isSharedCheck_2548_;
goto v_resetjp_2542_;
}
v_resetjp_2542_:
{
lean_object* v___x_2546_; 
if (v_isShared_2544_ == 0)
{
v___x_2546_ = v___x_2543_;
goto v_reusejp_2545_;
}
else
{
lean_object* v_reuseFailAlloc_2547_; 
v_reuseFailAlloc_2547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2547_, 0, v_a_2541_);
v___x_2546_ = v_reuseFailAlloc_2547_;
goto v_reusejp_2545_;
}
v_reusejp_2545_:
{
return v___x_2546_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___boxed(lean_object* v_x_2549_, lean_object* v_y_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_){
_start:
{
lean_object* v_res_2563_; 
v_res_2563_ = l_Lean_Meta_Grind_Arith_Linear_addOcc(v_x_2549_, v_y_2550_, v_a_2551_, v_a_2552_, v_a_2553_, v_a_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_);
lean_dec(v_a_2561_);
lean_dec_ref(v_a_2560_);
lean_dec(v_a_2559_);
lean_dec_ref(v_a_2558_);
lean_dec(v_a_2557_);
lean_dec_ref(v_a_2556_);
lean_dec(v_a_2555_);
lean_dec_ref(v_a_2554_);
lean_dec(v_a_2553_);
lean_dec(v_a_2552_);
lean_dec(v_a_2551_);
return v_res_2563_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0(lean_object* v_00_u03b2_2564_, lean_object* v_k_2565_, lean_object* v_t_2566_){
_start:
{
uint8_t v___x_2567_; 
v___x_2567_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_k_2565_, v_t_2566_);
return v___x_2567_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___boxed(lean_object* v_00_u03b2_2568_, lean_object* v_k_2569_, lean_object* v_t_2570_){
_start:
{
uint8_t v_res_2571_; lean_object* v_r_2572_; 
v_res_2571_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0(v_00_u03b2_2568_, v_k_2569_, v_t_2570_);
lean_dec(v_t_2570_);
lean_dec(v_k_2569_);
v_r_2572_ = lean_box(v_res_2571_);
return v_r_2572_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1(lean_object* v_00_u03b2_2573_, lean_object* v_k_2574_, lean_object* v_v_2575_, lean_object* v_t_2576_, lean_object* v_hl_2577_){
_start:
{
lean_object* v___x_2578_; 
v___x_2578_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_k_2574_, v_v_2575_, v_t_2576_);
return v___x_2578_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go(lean_object* v_y_2579_, lean_object* v_p_2580_, lean_object* v_a_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_, lean_object* v_a_2591_){
_start:
{
if (lean_obj_tag(v_p_2580_) == 1)
{
lean_object* v_v_2593_; lean_object* v_p_2594_; lean_object* v___x_2595_; 
v_v_2593_ = lean_ctor_get(v_p_2580_, 1);
lean_inc(v_v_2593_);
v_p_2594_ = lean_ctor_get(v_p_2580_, 2);
lean_inc(v_p_2594_);
lean_dec_ref_known(v_p_2580_, 3);
lean_inc(v_y_2579_);
v___x_2595_ = l_Lean_Meta_Grind_Arith_Linear_addOcc(v_v_2593_, v_y_2579_, v_a_2581_, v_a_2582_, v_a_2583_, v_a_2584_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_);
if (lean_ptr_tag(v___x_2595_) == 0)
{
lean_dec_ref_known(v___x_2595_, 1);
v_p_2580_ = v_p_2594_;
goto _start;
}
else
{
lean_dec(v_p_2594_);
lean_dec(v_y_2579_);
return v___x_2595_;
}
}
else
{
lean_object* v___x_2597_; lean_object* v___x_2598_; 
lean_dec(v_p_2580_);
lean_dec(v_y_2579_);
v___x_2597_ = lean_box(0);
v___x_2598_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2598_, 0, v___x_2597_);
return v___x_2598_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go___boxed(lean_object* v_y_2599_, lean_object* v_p_2600_, lean_object* v_a_2601_, lean_object* v_a_2602_, lean_object* v_a_2603_, lean_object* v_a_2604_, lean_object* v_a_2605_, lean_object* v_a_2606_, lean_object* v_a_2607_, lean_object* v_a_2608_, lean_object* v_a_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_, lean_object* v_a_2612_){
_start:
{
lean_object* v_res_2613_; 
v_res_2613_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go(v_y_2599_, v_p_2600_, v_a_2601_, v_a_2602_, v_a_2603_, v_a_2604_, v_a_2605_, v_a_2606_, v_a_2607_, v_a_2608_, v_a_2609_, v_a_2610_, v_a_2611_);
lean_dec(v_a_2611_);
lean_dec_ref(v_a_2610_);
lean_dec(v_a_2609_);
lean_dec_ref(v_a_2608_);
lean_dec(v_a_2607_);
lean_dec_ref(v_a_2606_);
lean_dec(v_a_2605_);
lean_dec_ref(v_a_2604_);
lean_dec(v_a_2603_);
lean_dec(v_a_2602_);
lean_dec(v_a_2601_);
return v_res_2613_;
}
}
static lean_object* _init_l_Lean_Grind_Linarith_Poly_updateOccs___closed__1(void){
_start:
{
lean_object* v___x_2615_; lean_object* v___x_2616_; 
v___x_2615_ = ((lean_object*)(l_Lean_Grind_Linarith_Poly_updateOccs___closed__0));
v___x_2616_ = l_Lean_stringToMessageData(v___x_2615_);
return v___x_2616_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_updateOccs(lean_object* v_p_2617_, lean_object* v_a_2618_, lean_object* v_a_2619_, lean_object* v_a_2620_, lean_object* v_a_2621_, lean_object* v_a_2622_, lean_object* v_a_2623_, lean_object* v_a_2624_, lean_object* v_a_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_){
_start:
{
if (lean_obj_tag(v_p_2617_) == 1)
{
lean_object* v_v_2630_; lean_object* v_p_2631_; lean_object* v___x_2632_; 
v_v_2630_ = lean_ctor_get(v_p_2617_, 1);
lean_inc(v_v_2630_);
v_p_2631_ = lean_ctor_get(v_p_2617_, 2);
lean_inc(v_p_2631_);
lean_dec_ref_known(v_p_2617_, 3);
v___x_2632_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go(v_v_2630_, v_p_2631_, v_a_2618_, v_a_2619_, v_a_2620_, v_a_2621_, v_a_2622_, v_a_2623_, v_a_2624_, v_a_2625_, v_a_2626_, v_a_2627_, v_a_2628_);
return v___x_2632_;
}
else
{
lean_object* v___x_2633_; lean_object* v___x_2634_; 
lean_dec(v_p_2617_);
v___x_2633_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_updateOccs___closed__1, &l_Lean_Grind_Linarith_Poly_updateOccs___closed__1_once, _init_l_Lean_Grind_Linarith_Poly_updateOccs___closed__1);
v___x_2634_ = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_2633_, v_a_2625_, v_a_2626_, v_a_2627_, v_a_2628_);
return v___x_2634_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_updateOccs___boxed(lean_object* v_p_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_, lean_object* v_a_2639_, lean_object* v_a_2640_, lean_object* v_a_2641_, lean_object* v_a_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_, lean_object* v_a_2646_, lean_object* v_a_2647_){
_start:
{
lean_object* v_res_2648_; 
v_res_2648_ = l_Lean_Grind_Linarith_Poly_updateOccs(v_p_2635_, v_a_2636_, v_a_2637_, v_a_2638_, v_a_2639_, v_a_2640_, v_a_2641_, v_a_2642_, v_a_2643_, v_a_2644_, v_a_2645_, v_a_2646_);
lean_dec(v_a_2646_);
lean_dec_ref(v_a_2645_);
lean_dec(v_a_2644_);
lean_dec_ref(v_a_2643_);
lean_dec(v_a_2642_);
lean_dec_ref(v_a_2641_);
lean_dec(v_a_2640_);
lean_dec_ref(v_a_2639_);
lean_dec(v_a_2638_);
lean_dec(v_a_2637_);
lean_dec(v_a_2636_);
return v_res_2648_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_findVarToSubst(lean_object* v_p_2649_, lean_object* v_a_2650_, lean_object* v_a_2651_, lean_object* v_a_2652_, lean_object* v_a_2653_, lean_object* v_a_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_, lean_object* v_a_2660_){
_start:
{
if (!lean_is_scalar(v_p_2649_))
{
lean_object* v_k_2664_; lean_object* v_v_2665_; lean_object* v_p_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; 
v_k_2664_ = lean_ctor_get(v_p_2649_, 0);
v_v_2665_ = lean_ctor_get(v_p_2649_, 1);
v_p_2666_ = lean_ctor_get(v_p_2649_, 2);
v___x_2667_ = lean_box(0);
v___x_2668_ = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_2650_, v_a_2651_, v_a_2652_, v_a_2653_, v_a_2654_, v_a_2655_, v_a_2656_, v_a_2657_, v_a_2658_, v_a_2659_, v_a_2660_);
if (lean_ptr_tag(v___x_2668_) == 0)
{
lean_object* v_a_2669_; lean_object* v___x_2671_; uint8_t v_isShared_2672_; uint8_t v_isSharedCheck_2694_; 
v_a_2669_ = lean_ctor_get(v___x_2668_, 0);
v_isSharedCheck_2694_ = !lean_is_exclusive(v___x_2668_);
if (v_isSharedCheck_2694_ == 0)
{
v___x_2671_ = v___x_2668_;
v_isShared_2672_ = v_isSharedCheck_2694_;
goto v_resetjp_2670_;
}
else
{
lean_inc(v_a_2669_);
lean_dec(v___x_2668_);
v___x_2671_ = lean_box(0);
v_isShared_2672_ = v_isSharedCheck_2694_;
goto v_resetjp_2670_;
}
v_resetjp_2670_:
{
lean_object* v___y_2674_; lean_object* v_elimEqs_2689_; lean_object* v_size_2690_; uint8_t v___x_2691_; 
v_elimEqs_2689_ = lean_ctor_get(v_a_2669_, 38);
lean_inc_ref(v_elimEqs_2689_);
lean_dec(v_a_2669_);
v_size_2690_ = lean_ctor_get(v_elimEqs_2689_, 2);
v___x_2691_ = lean_nat_dec_lt(v_v_2665_, v_size_2690_);
if (v___x_2691_ == 0)
{
lean_object* v___x_2692_; 
lean_dec_ref(v_elimEqs_2689_);
v___x_2692_ = l_outOfBounds___redArg(v___x_2667_);
v___y_2674_ = v___x_2692_;
goto v___jp_2673_;
}
else
{
lean_object* v___x_2693_; 
v___x_2693_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2667_, v_elimEqs_2689_, v_v_2665_);
lean_dec_ref(v_elimEqs_2689_);
v___y_2674_ = v___x_2693_;
goto v___jp_2673_;
}
v___jp_2673_:
{
if (lean_obj_tag(v___y_2674_) == 1)
{
lean_object* v_val_2675_; lean_object* v___x_2677_; uint8_t v_isShared_2678_; uint8_t v_isSharedCheck_2687_; 
v_val_2675_ = lean_ctor_get(v___y_2674_, 0);
v_isSharedCheck_2687_ = !lean_is_exclusive(v___y_2674_);
if (v_isSharedCheck_2687_ == 0)
{
v___x_2677_ = v___y_2674_;
v_isShared_2678_ = v_isSharedCheck_2687_;
goto v_resetjp_2676_;
}
else
{
lean_inc(v_val_2675_);
lean_dec(v___y_2674_);
v___x_2677_ = lean_box(0);
v_isShared_2678_ = v_isSharedCheck_2687_;
goto v_resetjp_2676_;
}
v_resetjp_2676_:
{
lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2682_; 
lean_inc(v_v_2665_);
v___x_2679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2679_, 0, v_v_2665_);
lean_ctor_set(v___x_2679_, 1, v_val_2675_);
lean_inc(v_k_2664_);
v___x_2680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2680_, 0, v_k_2664_);
lean_ctor_set(v___x_2680_, 1, v___x_2679_);
if (v_isShared_2678_ == 0)
{
lean_ctor_set(v___x_2677_, 0, v___x_2680_);
v___x_2682_ = v___x_2677_;
goto v_reusejp_2681_;
}
else
{
lean_object* v_reuseFailAlloc_2686_; 
v_reuseFailAlloc_2686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2686_, 0, v___x_2680_);
v___x_2682_ = v_reuseFailAlloc_2686_;
goto v_reusejp_2681_;
}
v_reusejp_2681_:
{
lean_object* v___x_2684_; 
if (v_isShared_2672_ == 0)
{
lean_ctor_set(v___x_2671_, 0, v___x_2682_);
v___x_2684_ = v___x_2671_;
goto v_reusejp_2683_;
}
else
{
lean_object* v_reuseFailAlloc_2685_; 
v_reuseFailAlloc_2685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2685_, 0, v___x_2682_);
v___x_2684_ = v_reuseFailAlloc_2685_;
goto v_reusejp_2683_;
}
v_reusejp_2683_:
{
return v___x_2684_;
}
}
}
}
else
{
lean_dec(v___y_2674_);
lean_del_object(v___x_2671_);
v_p_2649_ = v_p_2666_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_2695_; lean_object* v___x_2697_; uint8_t v_isShared_2698_; uint8_t v_isSharedCheck_2702_; 
v_a_2695_ = lean_ctor_get(v___x_2668_, 0);
v_isSharedCheck_2702_ = !lean_is_exclusive(v___x_2668_);
if (v_isSharedCheck_2702_ == 0)
{
v___x_2697_ = v___x_2668_;
v_isShared_2698_ = v_isSharedCheck_2702_;
goto v_resetjp_2696_;
}
else
{
lean_inc(v_a_2695_);
lean_dec(v___x_2668_);
v___x_2697_ = lean_box(0);
v_isShared_2698_ = v_isSharedCheck_2702_;
goto v_resetjp_2696_;
}
v_resetjp_2696_:
{
lean_object* v___x_2700_; 
if (v_isShared_2698_ == 0)
{
v___x_2700_ = v___x_2697_;
goto v_reusejp_2699_;
}
else
{
lean_object* v_reuseFailAlloc_2701_; 
v_reuseFailAlloc_2701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2701_, 0, v_a_2695_);
v___x_2700_ = v_reuseFailAlloc_2701_;
goto v_reusejp_2699_;
}
v_reusejp_2699_:
{
return v___x_2700_;
}
}
}
}
else
{
lean_object* v___x_2662_; lean_object* v___x_2663_; 
v___x_2662_ = lean_box(0);
v___x_2663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2663_, 0, v___x_2662_);
return v___x_2663_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_findVarToSubst___boxed(lean_object* v_p_2703_, lean_object* v_a_2704_, lean_object* v_a_2705_, lean_object* v_a_2706_, lean_object* v_a_2707_, lean_object* v_a_2708_, lean_object* v_a_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_, lean_object* v_a_2715_){
_start:
{
lean_object* v_res_2716_; 
v_res_2716_ = l_Lean_Grind_Linarith_Poly_findVarToSubst(v_p_2703_, v_a_2704_, v_a_2705_, v_a_2706_, v_a_2707_, v_a_2708_, v_a_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_, v_a_2714_);
lean_dec(v_a_2714_);
lean_dec_ref(v_a_2713_);
lean_dec(v_a_2712_);
lean_dec_ref(v_a_2711_);
lean_dec(v_a_2710_);
lean_dec_ref(v_a_2709_);
lean_dec(v_a_2708_);
lean_dec_ref(v_a_2707_);
lean_dec(v_a_2706_);
lean_dec(v_a_2705_);
lean_dec(v_a_2704_);
lean_dec(v_p_2703_);
return v_res_2716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffsAux(lean_object* v_x_2717_, lean_object* v_x_2718_){
_start:
{
if (!lean_is_scalar(v_x_2717_))
{
lean_object* v_k_2719_; lean_object* v_p_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; 
v_k_2719_ = lean_ctor_get(v_x_2717_, 0);
v_p_2720_ = lean_ctor_get(v_x_2717_, 2);
v___x_2721_ = lean_nat_to_int(v_x_2718_);
v___x_2722_ = l_Int_gcd(v_k_2719_, v___x_2721_);
lean_dec(v___x_2721_);
v_x_2717_ = v_p_2720_;
v_x_2718_ = v___x_2722_;
goto _start;
}
else
{
return v_x_2718_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffsAux___boxed(lean_object* v_x_2724_, lean_object* v_x_2725_){
_start:
{
lean_object* v_res_2726_; 
v_res_2726_ = l_Lean_Grind_Linarith_Poly_gcdCoeffsAux(v_x_2724_, v_x_2725_);
lean_dec(v_x_2724_);
return v_res_2726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffs(lean_object* v_p_2727_){
_start:
{
if (!lean_is_scalar(v_p_2727_))
{
lean_object* v_k_2729_; lean_object* v_p_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; 
v_k_2729_ = lean_ctor_get(v_p_2727_, 0);
v_p_2730_ = lean_ctor_get(v_p_2727_, 2);
v___x_2731_ = lean_nat_abs(v_k_2729_);
v___x_2732_ = l_Lean_Grind_Linarith_Poly_gcdCoeffsAux(v_p_2730_, v___x_2731_);
return v___x_2732_;
}
else
{
lean_object* v___x_2728_; 
v___x_2728_ = lean_unsigned_to_nat(1u);
return v___x_2728_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffs___boxed(lean_object* v_p_2733_){
_start:
{
lean_object* v_res_2734_; 
v_res_2734_ = l_Lean_Grind_Linarith_Poly_gcdCoeffs(v_p_2733_);
lean_dec(v_p_2733_);
return v_res_2734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_div(lean_object* v_p_2735_, lean_object* v_k_2736_){
_start:
{
if (!lean_is_scalar(v_p_2735_))
{
lean_object* v_k_2737_; lean_object* v_v_2738_; lean_object* v_p_2739_; lean_object* v___x_2741_; uint8_t v_isShared_2742_; uint8_t v_isSharedCheck_2748_; 
v_k_2737_ = lean_ctor_get(v_p_2735_, 0);
v_v_2738_ = lean_ctor_get(v_p_2735_, 1);
v_p_2739_ = lean_ctor_get(v_p_2735_, 2);
v_isSharedCheck_2748_ = !lean_is_exclusive(v_p_2735_);
if (v_isSharedCheck_2748_ == 0)
{
v___x_2741_ = v_p_2735_;
v_isShared_2742_ = v_isSharedCheck_2748_;
goto v_resetjp_2740_;
}
else
{
lean_inc(v_p_2739_);
lean_inc(v_v_2738_);
lean_inc(v_k_2737_);
lean_dec(v_p_2735_);
v___x_2741_ = lean_box(0);
v_isShared_2742_ = v_isSharedCheck_2748_;
goto v_resetjp_2740_;
}
v_resetjp_2740_:
{
lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2746_; 
v___x_2743_ = lean_int_ediv(v_k_2737_, v_k_2736_);
lean_dec(v_k_2737_);
v___x_2744_ = l_Lean_Grind_Linarith_Poly_div(v_p_2739_, v_k_2736_);
if (v_isShared_2742_ == 0)
{
lean_ctor_set(v___x_2741_, 2, v___x_2744_);
lean_ctor_set(v___x_2741_, 0, v___x_2743_);
v___x_2746_ = v___x_2741_;
goto v_reusejp_2745_;
}
else
{
lean_object* v_reuseFailAlloc_2747_; 
v_reuseFailAlloc_2747_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2747_, 0, v___x_2743_);
lean_ctor_set(v_reuseFailAlloc_2747_, 1, v_v_2738_);
lean_ctor_set(v_reuseFailAlloc_2747_, 2, v___x_2744_);
v___x_2746_ = v_reuseFailAlloc_2747_;
goto v_reusejp_2745_;
}
v_reusejp_2745_:
{
return v___x_2746_;
}
}
}
else
{
return v_p_2735_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_div___boxed(lean_object* v_p_2749_, lean_object* v_k_2750_){
_start:
{
lean_object* v_res_2751_; 
v_res_2751_ = l_Lean_Grind_Linarith_Poly_div(v_p_2749_, v_k_2750_);
lean_dec(v_k_2750_);
return v_res_2751_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0(void){
_start:
{
lean_object* v___x_2752_; lean_object* v___x_2753_; 
v___x_2752_ = lean_unsigned_to_nat(1u);
v___x_2753_ = lean_nat_to_int(v___x_2752_);
return v___x_2753_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1(void){
_start:
{
lean_object* v___x_2754_; lean_object* v___x_2755_; 
v___x_2754_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0);
v___x_2755_ = lean_int_neg(v___x_2754_);
return v___x_2755_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go(lean_object* v_k_2756_, lean_object* v_x_2757_, lean_object* v_p_2758_){
_start:
{
lean_object* v___x_2759_; uint8_t v___x_2760_; 
v___x_2759_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0);
v___x_2760_ = lean_int_dec_eq(v_k_2756_, v___x_2759_);
if (v___x_2760_ == 0)
{
lean_object* v___x_2761_; uint8_t v___x_2762_; 
v___x_2761_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1);
v___x_2762_ = lean_int_dec_eq(v_k_2756_, v___x_2761_);
if (v___x_2762_ == 0)
{
if (!lean_is_scalar(v_p_2758_))
{
lean_object* v_k_2764_; lean_object* v_v_2765_; lean_object* v_p_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; uint8_t v___x_2769_; 
v_k_2764_ = lean_ctor_get(v_p_2758_, 0);
lean_inc(v_k_2764_);
v_v_2765_ = lean_ctor_get(v_p_2758_, 1);
lean_inc(v_v_2765_);
v_p_2766_ = lean_ctor_get(v_p_2758_, 2);
lean_inc(v_p_2766_);
lean_dec_ref_known(v_p_2758_, 3);
v___x_2767_ = lean_nat_abs(v_k_2764_);
v___x_2768_ = lean_nat_abs(v_k_2756_);
v___x_2769_ = lean_nat_dec_lt(v___x_2767_, v___x_2768_);
lean_dec(v___x_2768_);
lean_dec(v___x_2767_);
if (v___x_2769_ == 0)
{
lean_dec(v_v_2765_);
lean_dec(v_k_2764_);
v_p_2758_ = v_p_2766_;
goto _start;
}
else
{
lean_dec(v_x_2757_);
lean_dec(v_k_2756_);
v_k_2756_ = v_k_2764_;
v_x_2757_ = v_v_2765_;
v_p_2758_ = v_p_2766_;
goto _start;
}
}
else
{
lean_object* v___x_2763_; 
v___x_2763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2763_, 0, v_k_2756_);
lean_ctor_set(v___x_2763_, 1, v_x_2757_);
return v___x_2763_;
}
}
else
{
lean_object* v___x_2772_; 
lean_dec(v_p_2758_);
v___x_2772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2772_, 0, v_k_2756_);
lean_ctor_set(v___x_2772_, 1, v_x_2757_);
return v___x_2772_;
}
}
else
{
lean_object* v___x_2773_; 
lean_dec(v_p_2758_);
v___x_2773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2773_, 0, v_k_2756_);
lean_ctor_set(v___x_2773_, 1, v_x_2757_);
return v___x_2773_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_pickVarToElim_x3f(lean_object* v_p_2774_){
_start:
{
if (!lean_is_scalar(v_p_2774_))
{
lean_object* v_k_2776_; lean_object* v_v_2777_; lean_object* v_p_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; 
v_k_2776_ = lean_ctor_get(v_p_2774_, 0);
lean_inc(v_k_2776_);
v_v_2777_ = lean_ctor_get(v_p_2774_, 1);
lean_inc(v_v_2777_);
v_p_2778_ = lean_ctor_get(v_p_2774_, 2);
lean_inc(v_p_2778_);
lean_dec_ref_known(v_p_2774_, 3);
v___x_2779_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go(v_k_2776_, v_v_2777_, v_p_2778_);
v___x_2780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2779_);
return v___x_2780_;
}
else
{
lean_object* v___x_2775_; 
v___x_2775_ = lean_box(0);
return v___x_2775_;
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
